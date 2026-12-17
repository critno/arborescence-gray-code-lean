import BoundedInduction
import RowWalkSplice
set_option autoImplicit false
namespace Knuth

variable {V E : Type} (G : Digraph V E) (r : V) [DecidableEq V] [DecidableEq E]
local notation "Head" => {x : V // x ≠ r}
local notation "Tree" => ParentMap G r

def GrayFrom (a : Tree) : Prop :=
  ∃ l : List Tree, l.Nodup ∧ (∀ t, t ∈ l ↔ Valid G r t) ∧
    Adjacent (Exchange G r) l ∧ l.head? = some a

omit [DecidableEq E] in
theorem GrayFrom.provide {a : Tree} (g : GrayFrom G r a)
    {p : List E} (hp : Extends G r a p) : ∃ l, ListsAll G r p l := by
  obtain ⟨l,nd,cov,adj,hd⟩ := g
  obtain ⟨tl,eq⟩ := List.head?_eq_some_iff.mp hd
  exact ⟨l,nd,cov,adj,a,tl,eq,hp⟩

/-- Strengthening of the old assembly theorem retaining the exact starting
    tree, whether it is the original copy or the new copy. -/
theorem gray_from_compatible_splice
    (x : {x : V // x ≠ r}) (e f : {e : E // G.head e = x.val})
    (he : G.tail e.val = r) (hfe : f ≠ e)
    (first : Bool × ParentMap G r) (row : ParentMap G r)
    (base : List (ParentMap G r))
    (bc : ∀ a, a ∈ base ↔ Valid G r a ∧ a x ≠ e)
    (front : List (Bool × ParentMap G r))
    (fc : ∀ p, p ∈ front ↔ p.2 ∈ base ∧ (p.1 = true → rowFlag G r x f p.2 = true))
    (fd : front.Nodup) (fa : Adjacent (SegmentMove (rowFlag G r x f) (Exchange G r)) front)
    (fs : front.head? = some first) (fe : front.getLast? = some (true,row))
    (aux : List (ParentMap (auxGraph G r (G.tail f.val)) x.val))
    (ac : ∀ b, b ∈ aux ↔ Valid (auxGraph G r (G.tail f.val)) x.val b)
    (ad : aux.Nodup) (aa : Adjacent (Exchange (auxGraph G r (G.tail f.val)) x.val) aux)
    (auxStart : ParentMap (auxGraph G r (G.tail f.val)) x.val)
    (ah : aux.head? = some auxStart)
    (seam : Exchange G r (replace G r row x e)
      (fromAux G r x e (G.tail f.val) auxStart)) :
    GrayFrom G r (origTrack G r x e first) := by
  let z := G.tail f.val
  let L := front.map (origTrack G r x e)
  let T := aux.map (fromAux G r x e z)
  have ld : L.Nodup := by
    apply nodup_map_mem front _ fd
    intro p hp q hq h
    apply origTrack_inj_on_segment G r x f e base (fun a ha => ((bc a).mp ha).2) ?_ ?_ h
    · exact (mem_segmentLift _ _ _ _).mpr ((fc p).mp hp)
    · exact (mem_segmentLift _ _ _ _).mpr ((fc q).mp hq)
  have td : T.Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact ad.imp fun h eq => h (fromAux_injective G r x e z eq)
  have lAdj : Adjacent (Exchange G r) L := by
    apply adjacent_map_mem (origTrack G r x e) front fa
    intro p hp q hq h
    have hp := (fc p).mp hp
    have hq := (fc q).mp hq
    exact origTrack_move G r x f e p q hp.2 hq.2 ((bc p.2).mp hp.1).2 ((bc q.2).mp hq.1).2 h
  have tAdj : Adjacent (Exchange G r) T :=
    adjacent_map _ (fun a b h => fromAux_exchange G r x e z a b h) aux aa
  refine ⟨L ++ T, ?_, ?_, ?_, ?_⟩
  · rw [List.Nodup, List.pairwise_append]
    refine ⟨ld,td,?_⟩
    intro a ha b hb eq
    subst b
    obtain ⟨⟨bit,p⟩,hp,rfl⟩ := List.mem_map.mp ha
    obtain ⟨b,hb,hbEq⟩ := List.mem_map.mp hb
    have hbV := (ac b).mp hb
    obtain ⟨hpBase,hpTrack⟩ := (fc (bit,p)).mp hp
    have hpV := ((bc p).mp hpBase).1
    have hpNo := ((bc p).mp hpBase).2
    cases bit
    · exact hpNo ((congrFun hbEq x).symm.trans (chosen_at_fromAux G r x e z b))
    · have hpf : p x = f := (rowFlag_iff G r x f p).mp (hpTrack rfl)
      change fromAux G r x e z b = replace G r p x e at hbEq
      let q := replace G r p x e
      have hqV : Valid G r q := valid_replace_root G r p x e he hpV
      have hqE : q x = e := replace_at G r p x e
      have haV : Valid (auxGraph G r z) x.val (toAux G r x.val z q) := by
        change fromAux G r x e z b = q at hbEq
        rw [← hbEq,to_from_aux]
        exact hbV
      have hqF : replace G r q x f = p := by
        rw [← hpf]
        exact replace_restore G r p x e
      have hfV : Valid G r (replace G r q x f) := hqF.symm ▸ hpV
      exact (e_tree_row_iff_not_aux G r x e f he q hqV hqE).mp hfV haV
  · intro q
    constructor
    · intro h
      rcases List.mem_append.mp h with hm | hm
      · obtain ⟨⟨bit,p⟩,hp,rfl⟩ := List.mem_map.mp hm
        have hpV := ((bc p).mp ((fc (bit,p)).mp hp).1).1
        cases bit
        · exact hpV
        · exact valid_replace_root G r p x e he hpV
      · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
        exact fromAux_valid_of_valid G r x e he z b ((ac b).mp hb)
    · intro hq
      by_cases hex : q x = e
      · by_cases hAux : Valid (auxGraph G r z) x.val (toAux G r x.val z q)
        · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr
            ⟨toAux G r x.val z q,(ac _).mpr hAux,from_to_aux G r x e z q hex⟩))
        · have hfV := (e_tree_row_iff_not_aux G r x e f he q hq hex).mpr hAux
          let p := replace G r q x f
          have hpf : p x = f := replace_at G r q x f
          have hpBase : p ∈ base := (bc p).mpr ⟨hfV,fun h => hfe (hpf.symm.trans h)⟩
          apply List.mem_append.mpr
          apply Or.inl
          apply List.mem_map.mpr
          refine ⟨(true,p), (fc _).mpr ⟨hpBase,fun _ => (rowFlag_iff G r x f p).mpr hpf⟩,?_⟩
          change replace G r (replace G r q x f) x e = q
          rw [← hex]
          exact replace_restore G r q x f
      · apply List.mem_append.mpr
        apply Or.inl
        exact List.mem_map.mpr ⟨(false,q),(fc _).mpr ⟨(bc _).mpr ⟨hq,hex⟩,by simp⟩,rfl⟩
  · apply adjacent_append _ _ lAdj tAdj
    intro a b ha hb
    change (front.map (origTrack G r x e)).getLast? = some a at ha
    change (aux.map (fromAux G r x e z)).head? = some b at hb
    rw [List.getLast?_map, fe] at ha
    rw [List.head?_map, ah] at hb
    have second : fromAux G r x e z auxStart = b := Option.some.inj hb
    have first : replace G r row x e = a := Option.some.inj ha
    change fromAux G r x e (G.tail f.val) auxStart = b at second
    rw [← first, ← second]
    exact seam
  · change (L ++ T).head? = some (origTrack G r x e first)
    rw [List.head?_append]
    change ((front.map (origTrack G r x e)).head?.or _) = _
    rw [List.head?_map, fs]
    rfl

def Front (x : Head) (f : {e : E // G.head e = x.val})
    (Q : List Tree) (b : Bool) (Y X : Tree) : Prop :=
  ∃ front : List (Bool × Tree), front.head? = some (b,Y) ∧
    front.getLast? = some (true,X) ∧
    Adjacent (SegmentMove (rowFlag G r x f) (Exchange G r)) front ∧ front.Nodup ∧
    (∀ a, a ∈ front ↔ a.2 ∈ Q ∧ (a.1 = true → rowFlag G r x f a.2 = true))

theorem complete_front (x : Head) (e f : {e : E // G.head e = x.val})
    (he : G.tail e.val = r) (hfe : f ≠ e) (Q : List Tree)
    (base : DeletionOrder G r x e Q)
    (b : Bool) (Y X : Tree) (candidate : Seam G r x e f X)
    (arranged : Front G r x f Q b Y X) : GrayFrom G r (origTrack G r x e (b,Y)) := by
  obtain ⟨_,_,s,l,nd,cov,adj,link⟩ := candidate
  obtain ⟨front,h,t,a,n,m⟩ := arranged
  exact gray_from_compatible_splice G r x e f he hfe (b,Y) X Q base.2.1
    front m n a h t (s::l) cov nd adj s rfl link

theorem free_start_front (vs : List V) (nd : vs.Nodup) (cov : ∀ z, z ∈ vs)
    (x : Head) (e f : {e : E // G.head e = x.val}) (hfe : f ≠ e)
    (Q : List Tree) (base : DeletionOrder G r x e Q)
    (Y q X : Tree) (hd : Q.head? = some Y) (tl : Q.getLast? = some q)
    (qf : q x = f) (vx : Valid G r X) (xf : X x = f) :
    ∃ b, Front G r x f Q b Y X ∧ (b = true → Y x = f) ∧ (Y = X → b = false) := by
  classical
  have vq := ((base.2.1 q).mp (List.mem_of_getLast? tl)).1
  obtain ⟨l,h,t,a,m⟩ := row_walk_exists G r vs nd cov x f q X vq vx qf xf
  obtain ⟨front,b,fh,ft,fa,fn,fm,same⟩ := row_walk_splice (Exchange G r)
    (fun _ _ => exchange_symm G r) (rowFlag G r x f) Q l Y q X hd tl base.2.2 base.1
    h t a (by
      intro y hy
      obtain ⟨vy,yf⟩ := m y hy
      exact ⟨(base.2.1 y).mpr ⟨vy,fun eq => hfe (yf.symm.trans eq)⟩,
        (rowFlag_iff G r x f y).mpr yf⟩) false
  refine ⟨b,⟨front,fh,ft,fa,fn,fm⟩,?_,same⟩
  intro hb
  have mem : (b,Y) ∈ front := by
    obtain ⟨_,rfl⟩ := List.head?_eq_some_iff.mp fh
    exact List.mem_cons_self
  exact (rowFlag_iff G r x f Y).mp (((fm _).mp mem).2 hb)

/-- Unconditional splice with an arbitrary seam whenever the prescribed
    path does not meet the split head, or the first row is single.
    No auxiliary existence, reservation or connector hypotheses are supplied. -/
theorem free_start_split (vs : List V) (nd : vs.Nodup) (cov : ∀ z, z ∈ vs)
    (x : Head) (e : {e : E // G.head e = x.val}) (he : G.tail e.val = r)
    (p : List E) (Y : Tree) (rest : List Tree) (first : Extends G r Y p)
    (base : DeletionOrder G r x e (Y :: rest)) (q : Tree)
    (tl : (Y :: rest).getLast? = some q)
    (sol : SolvesA (auxGraph G r (G.tail (q x).val)) x.val)
    (free : Y x = q x → ∀ d ∈ p, G.head d ≠ x.val) :
    ∃ l, ListsAll G r p l := by
  have ⟨vq,ne⟩ := (base.2.1 q).mp (List.mem_of_getLast? tl)
  by_cases live : ∃ b, Valid (auxGraph G r (G.tail (q x).val)) x.val b
  · obtain ⟨X,s⟩ := seam_exists G r x e (q x) he sol live q vq rfl
    obtain ⟨b,front,cond,_⟩ := free_start_front G r vs nd cov x e (q x) ne (Y::rest)
      base Y q X rfl tl rfl s.1 s.2.1
    have start := complete_front G r x e (q x) he ne _ base b Y X s front
    apply GrayFrom.provide G r start
    cases b
    · exact first
    · intro d hd
      exact chosen_after_replace_away G r Y x e (free (cond rfl) d hd) (first d hd)
  · exact noAuxGraph_lists_all G r x (q x) e ne he p Y rest first base.1 base.2.1 base.2.2 live

theorem A_step_outside (vs : List V) (n : Nat)
    (nd : vs.Nodup) (cov : ∀ z, z ∈ vs)
    (bd : TreeBound G r n) (ih : SmallerA (vs.length+n))
    (x : Head) (e : {e : E // G.head e = x.val}) (he : G.tail e.val = r)
    (w : Tree) (hw : Valid G r w) (avoid : w x ≠ e)
    (p : List E) (hp : RootPath G r p) (outside : ∀ d ∈ p, G.head d ≠ x.val) :
    ∃ l, ListsAll G r p l := by
  have D := deletion_smaller G r vs n nd cov bd ih e.val (replace G r w x e)
    (valid_replace_root G r w x e he hw) (chosen_after_replace_at G r w x e)
  have no : e.val ∉ p := fun h => outside _ h e.property
  obtain ⟨Y,rest,first,base⟩ := deletion_order G r x e D p hp no w hw avoid
  obtain ⟨q,tl⟩ := Option.ne_none_iff_exists'.mp
    (show (Y::rest).getLast? ≠ none by simp)
  exact free_start_split G r vs nd cov x e he p Y rest first base q tl
    (aux_smaller G r vs n nd cov bd ih x e he (G.tail (q x).val) w hw avoid)
    (fun _ => outside)

end Knuth
#print axioms Knuth.gray_from_compatible_splice
#print axioms Knuth.free_start_front
#print axioms Knuth.free_start_split
#print axioms Knuth.A_step_outside
