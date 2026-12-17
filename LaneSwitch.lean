import CrossSeparator
set_option autoImplicit false
namespace Knuth.Twins
open Frontier
universe u
variable {A : Type u} {R : A → A → Prop} {r : A → Bool}
variable {p q l d : List A} {x y z t : A}

theorem trip_append (a : Trip R x y p) (b : Trip R z t q) (e : R y z) :
    Trip R x t (p ++ q) := by
  refine ⟨by simp [List.head?_append,a.start],by simp [List.getLast?_append,b.finish],?_⟩
  refine adjacent_append _ _ a.adj b.adj ?_
  intro s v hs hv
  have h₁ := Option.some.inj (a.finish.symm.trans hs)
  have h₂ := Option.some.inj (b.start.symm.trans hv)
  subst s;subst v;exact e

theorem four_nodup (n : (p ++ q).Nodup) (m : (l ++ d).Nodup)
    (dis : Apart (p ++ q) (l ++ d)) : (p ++ l ++ q ++ d).Nodup := by
  have old : ((p ++ q) ++ (l ++ d)).Nodup := by
    rw [List.Nodup,List.pairwise_append]
    exact ⟨n,m,fun a ha b hb e => dis _ ha (e ▸ hb)⟩
  have perm := ((List.perm_append_comm (l₁ := l) (l₂ := q)).append_left p).append_right d
  apply (show (p ++ l ++ q ++ d).Perm (p ++ q ++ (l ++ d)) by
    simpa only [List.append_assoc] using perm).nodup_iff.mpr old

theorem projected {a : A} {o : Option (Bool × A)} (h : o.map Prod.snd = some a) :
    ∃ b, o = some (b,a) := by
  cases o with
  | none => cases h
  | some p =>
    exact ⟨p.1,congrArg some (Prod.ext rfl (Option.some.inj h))⟩

theorem straight_trip (r : A → Bool) (a : Trip R x y p) (b : Bool) :
    Trip (SegmentMove r R) (b,x) (b,y) (p.map (fun z => (b,z))) := by
  exact ⟨by simp [a.start],by simp [a.finish],adjacent_map (fun z => (b,z))
    (fun _ _ e => Or.inr ⟨e,fun _ _ => rfl⟩) _ a.adj⟩

theorem straight_nodup (b : Bool) (n : p.Nodup) :
    (p.map (fun z => (b,z))).Nodup := by
  rw [List.Nodup,List.pairwise_map]
  exact n.imp fun e eq => e (congrArg Prod.snd eq)

def PairCover (L : List A) (a d : List (Bool × A)) : Prop :=
  (a ++ d).Nodup ∧ ∀ z, z ∈ a ++ d ↔ z.2 ∈ L

/-- One track through [u,X], and an independently oriented complementary
    crossing of the ladder from its first to last row. -/
theorem regular_lanes [DecidableEq A]
    (R : A → A → Prop) (sym : ∀ x y, R x y → R y x) (r : A → Bool)
    (L : List A) (F M U X : A) (h : L.head? = some F) (t : L.getLast? = some M)
    (all : ∀ y ∈ L, r y = true) (ad : Adjacent R L) (nd : L.Nodup)
    (u : U ∈ L) (x : X ∈ L) (b : Bool) :
    ∃ a d i j, Trip (SegmentMove r R) (i,F) (j,M) a ∧
      Trip (SegmentMove r R) (b,U) (b,X) d ∧ PairCover L a d := by
  obtain ⟨v,vi,vh,vt⟩ := interval_between L U X u x
  have vp : Trip R U X v := ⟨vh,vt,interval_adjacent sym vi ad⟩
  have vm : ∀ y ∈ v, r y = true := fun y m => all _ (interval_mem vi m)
  have vn := interval_nodup vi nd
  have lm : L ≠ [] := by intro e;rw [e] at h;cases h
  have range : ∃ pre mid post, L = pre ++ mid ++ post ∧
      ∀ y ∈ L, y ∈ v ↔ y ∈ mid := by
    obtain ⟨p,m,s,eq,or⟩ := vi
    refine ⟨p,m,s,eq,?_⟩
    intro y _
    rcases or with e | e
    · rw [e]
    · rw [e,List.mem_reverse]
  obtain ⟨z,c,g,zi,zm⟩ := make_complement R r v (fun _ => b) (true,L) ⟨lm,all⟩ nd ad vm (by
    obtain ⟨p,m,s,eq,mem⟩ := range
    exact fun _ => ⟨p,m,s,b,eq,mem,fun _ _ => rfl⟩)
  have hh := g.2.2.2.1.trans (congrArg List.head? zi)
  have ht := g.2.2.2.2.1.trans (congrArg List.getLast? zi)
  obtain ⟨i,ih⟩ := projected (hh.trans h)
  obtain ⟨j,jh⟩ := projected (ht.trans t)
  refine ⟨_,_,i,j,⟨ih,jh,g.2.2.1⟩,straight_trip r vp b,?_,?_⟩
  · rw [List.Nodup,List.pairwise_append]
    refine ⟨g.2.1,straight_nodup b vn,?_⟩
    intro a ha d hd e;subst d
    have md := (mem_straight b a v).mp hd
    exact ((zm a).mp ha).2.2 md.2 md.1
  · intro y
    rw [List.mem_append,zm,mem_straight]
    exact ⟨fun m => m.elim And.left (fun e => interval_mem vi e.2),
      fun m => if k : y.1 = b ∧ y.2 ∈ v then Or.inr k
        else Or.inl ⟨m,fun _ => all _ m,fun h eq => k ⟨eq,h⟩⟩⟩

theorem lane_end [DecidableEq A]
    (R : A → A → Prop) (sym : ∀ x y, R x y → R y x) (r : A → Bool)
    (L : List A) (F U : A) (h : L.head? = some F)
    (all : ∀ y ∈ L, r y = true) (ad : Adjacent R L) (nd : L.Nodup)
    (u : U ∈ L) (b : Bool) :
    ∃ a i, Trip (SegmentMove r R) (i,F) (b,U) a ∧ a.Nodup ∧ ∀ z, z ∈ a ↔ z.2 ∈ L := by
  obtain ⟨M,t⟩ : ∃ M, L.getLast? = some M := by
    apply Option.ne_none_iff_exists'.mp
    intro e;have eq := List.getLast?_eq_none_iff.mp e
    rw [eq] at h;cases h
  obtain ⟨v,vi,vh,vt⟩ := interval_between L M U (List.mem_of_getLast? t) u
  obtain ⟨a,i,ah,at',aa,an,am,_⟩ := row_walk_splice R sym r L v F M U h t ad nd vh vt
    (interval_adjacent sym vi ad) (fun y m => ⟨interval_mem vi m,all _ (interval_mem vi m)⟩) (!b)
  rw [Bool.not_not] at at'
  exact ⟨a,i,⟨ah,at',aa⟩,an,fun z => (am z).trans
    ⟨And.left,fun m => ⟨m,fun _ => all _ m⟩⟩⟩

theorem lane_terminal [DecidableEq A]
    (R : A → A → Prop) (r : A → Bool)
    (pre mid : List A) (F U : A) (h : (pre ++ mid).head? = some F)
    (t : mid.getLast? = some U)
    (all : ∀ y ∈ pre ++ mid, r y = true) (ad : Adjacent R (pre ++ mid)) (nd : (pre ++ mid).Nodup)
    (b : Bool) :
    ∃ a i, Trip (SegmentMove r R) (i,F) (b,U) a ∧ a.Nodup ∧
      ∀ z, z ∈ a ↔ z.2 ∈ pre ++ mid ∧ (z.2 ∈ mid → z.1 = b) := by
  let mark : A → Bool := fun y => decide (y ∈ mid)
  have f : ∀ y ∈ pre, mark y = false := by
    intro y hy;have no : y ∉ mid := fun m => (List.pairwise_append.mp nd).2.2 _ hy _ m rfl
    simp [mark,no]
  have m : ∀ y ∈ mid, mark y = true := by intro y hy;simp [mark,hy]
  obtain ⟨n,a,mem⟩ := reserveCandidate_correct mark R b pre mid [] (by simpa) (by simpa)
    f m (by simp)
  simp only [List.append_nil] at mem
  obtain ⟨i,hi⟩ := projected ((reserveCandidate_first b pre mid []).trans (by simpa using h))
  refine ⟨_,i,⟨hi,?_,seg_rows r _ a (fun z hz => all _ ((mem _).mp hz).1)⟩,n,mem⟩
  simp [reserveCandidate,rungZig,List.getLast?_append,t]

theorem meet_lanes [DecidableEq A]
    (R : A → A → Prop) (sym : ∀ x y, R x y → R y x) (r : A → Bool)
    (pre mid post : List A) (F M U X : A)
    (h : (pre ++ mid ++ post).head? = some F) (t : (pre ++ mid ++ post).getLast? = some M)
    (xh : mid.head? = some X) (ut : mid.getLast? = some U)
    (all : ∀ y ∈ pre ++ mid ++ post, r y = true)
    (ad : Adjacent R (pre ++ mid ++ post)) (nd : (pre ++ mid ++ post).Nodup)
    (b : Bool) :
    ∃ a d i j, Trip (SegmentMove r R) (i,F) (b,U) a ∧
      Trip (SegmentMove r R) (j,M) (!b,X) d ∧ PairCover (pre ++ mid ++ post) a d := by
  have n := List.pairwise_append.mp nd
  have hd : (pre ++ mid).head? = some F := by
    simpa [List.head?_append,xh] using h
  have rt : (post.reverse ++ mid.reverse).head? = some M := by
    simpa [List.head?_append,List.getLast?_append,ut] using t
  have nad : (post.reverse ++ mid.reverse).Nodup ∧ Adjacent R (mid ++ post) := by
    rw [← List.reverse_append]
    rw [List.append_assoc] at nd ad
    have nm : (mid ++ post).Nodup := (List.pairwise_append.mp nd).2.1
    exact ⟨List.pairwise_reverse.mpr (nm.imp fun e => Ne.symm e),
      (adjacent_append_parts _ _ ad).2.1⟩
  obtain ⟨a,i,ap,an,am⟩ := lane_terminal R r pre mid F U hd ut
    (fun _ m => all _ (List.mem_append_left _ m)) (adjacent_append_parts _ _ ad).1 n.1 b
  obtain ⟨d,j,dp,dn,dm⟩ := lane_terminal R r post.reverse mid.reverse M X rt (by simpa using xh)
    (fun y m => all _ (by
      rw [List.append_assoc]
      exact List.mem_append_right _ (List.mem_reverse.mp (by rw [List.reverse_append];exact m))))
    (by rw [← List.reverse_append];exact adjacent_reverse sym _ nad.2) nad.1 (!b)
  simp only [List.mem_append,List.mem_reverse] at dm
  refine ⟨_,_,i,j,ap,dp,?_,?_⟩
  · rw [List.Nodup,List.pairwise_append]
    refine ⟨an,dn,?_⟩
    intro z hz z' hz' e;subst z'
    obtain ⟨m,h⟩ := (am z).mp hz
    obtain ⟨t,k⟩ := (dm z).mp hz'
    have mm := t.resolve_left (fun v => n.2.2 _ m _ v rfl)
    exact (show b ≠ !b by cases b <;> decide) ((h mm).symm.trans (k mm))
  · intro z
    rw [List.mem_append,am,dm]
    refine Iff.trans ?_ List.mem_append.symm
    constructor
    · intro v
      rcases v with h | h
      · exact Or.inl h.1
      · exact h.1.elim Or.inr (fun k => Or.inl (List.mem_append_right _ k))
    · intro v
      by_cases m : z.2 ∈ mid
      · by_cases e : z.1 = b
        · exact Or.inl ⟨List.mem_append_right _ m,fun _ => e⟩
        · exact Or.inr ⟨Or.inr m,fun _ => Bool.eq_not_of_ne e⟩
      · exact v.elim (fun h => Or.inl ⟨h,fun k => (m k).elim⟩)
          (fun h => Or.inr ⟨Or.inl h,fun k => (m k).elim⟩)

/-- Opposite-track cover of an arbitrary ladder. If U lies weakly after
    X, the two paths use opposite copies of every row between X and U.
    If U lies before X, the two ordinary traversals are disjoint. -/
theorem switch_lanes [DecidableEq A]
    (R : A → A → Prop) (sym : ∀ x y, R x y → R y x) (r : A → Bool)
    (L : List A) (F M U X : A) (h : L.head? = some F) (t : L.getLast? = some M)
    (all : ∀ y ∈ L, r y = true) (ad : Adjacent R L) (nd : L.Nodup)
    (u : U ∈ L) (x : X ∈ L) (b : Bool) :
    ∃ a d i j, Trip (SegmentMove r R) (i,F) (b,U) a ∧
      Trip (SegmentMove r R) (j,M) (!b,X) d ∧ PairCover L a d := by
  obtain ⟨pre,post,e⟩ := split_point X L x
  subst L
  rcases List.mem_append.mp u with m | m
  · have ph : pre.head? = some F := by
      cases pre with
      | nil => cases m
      | cons y ys => exact h
    have n := List.pairwise_append.mp nd
    have a := adjacent_append_parts _ _ ad
    have nt : (X::post).Nodup := n.2.1
    have ct : (X::post).getLast? = some M :=
      (suffix_trip (show Trip R F M _ from ⟨h,t,ad⟩)).finish
    obtain ⟨l,i,lp,ln,lm⟩ := lane_end R sym r pre F U ph
      (fun _ k => all _ (List.mem_append_left _ k)) a.1 n.1 m b
    obtain ⟨d,j,dp,dn,dm⟩ := lane_end R sym r (X::post).reverse M X (by rw [List.head?_reverse,ct])
      (fun _ k => all _ (List.mem_append_right _ (List.mem_reverse.mp k)))
      (adjacent_reverse sym _ a.2.1) (List.pairwise_reverse.mpr (nt.imp fun e => Ne.symm e))
      (List.mem_reverse.mpr List.mem_cons_self) (!b)
    refine ⟨_,_,i,j,lp,dp,?_,?_⟩
    · rw [List.Nodup,List.pairwise_append]
      refine ⟨ln,dn,?_⟩
      intro a ha z hz eq;subst z
      exact n.2.2 _ ((lm _).mp ha) _ (List.mem_reverse.mp ((dm _).mp hz)) rfl
    · intro z;simp only [List.mem_append,lm,dm,List.mem_reverse]
  · obtain ⟨mid,rest,e,mh,mt⟩ := prefix_through X U post m
    rw [e,← List.append_assoc] at h t all ad nd ⊢
    exact meet_lanes R sym r pre mid rest F M U X h t mh mt all ad nd b

#print axioms regular_lanes
#print axioms switch_lanes
end Knuth.Twins

