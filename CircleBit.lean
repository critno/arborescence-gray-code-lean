import CircleClique
import CircleCycle
set_option autoImplicit false
namespace Knuth.Circle
open Reference
variable {A : Type}
theorem anchor_parity [DecidableEq A] (bit : Bool)
    (R : A → A → Prop) (sym : ∀ x y, R x y → R y x)
    (rows path : List A) (Y X : A)
    (rowhd : rows.head? = some Y) (rowAdj : Adjacent R rows) (rowNo : rows.Nodup)
    (pHd : path.head? = some Y) (pLast : path.getLast? = some X)
    (pAdj : Adjacent R path) (pNo : path.Nodup)
    (pMem : ∀ x ∈ path, x ∈ rows)
    (parity : ∃ k, path.length = k+k+(if bit then 0 else 1)) :
    ∃ p : List (Bool × A), p.head? = some (bit,Y) ∧ p.getLast? = some (true,X) ∧
      Adjacent (ProductMove Ne R) p ∧ p.Nodup ∧ (∀ a, a ∈ p ↔ a.2 ∈ rows) := by
  let mark : A → Bool := fun x => decide (x ∈ path)
  have mY : mark Y = true := by
    obtain ⟨l,e⟩ := List.head?_eq_some_iff.mp pHd
    simp [mark,e]
  have correct := partitionAnchors_correct mark rows
  have first := partitionAnchors_first mark Y rows rowhd mY
  cases ph : partitionAnchors mark rows with
  | mk pre bs =>
    rw [ph] at correct first
    change pre = [] at first
    subst pre
    obtain ⟨eq,anchors⟩ := correct
    simp only [List.nil_append] at eq
    have bNo : (bs.map Prod.fst).Nodup := by
      rw [anchors]
      exact List.filter_sublist.nodup rowNo
    have covers : ∀ x, x ∈ path ↔ x ∈ bs.map Prod.fst := by
      intro x
      rw [anchors,List.mem_filter]
      exact ⟨fun hx => ⟨pMem x hx,by simpa [mark]⟩,fun hx => by simpa [mark] using hx.2⟩
    obtain ⟨cs,per,keys⟩ := align_anchor_order path bs pNo bNo covers
    have valid : ∀ c ∈ cs, Adjacent R (blockRows c) :=
      fun c hc => blocks_adjacent R bs (eq.symm ▸ rowAdj) c (per.mem_iff.mp hc)
    have odd : ∃ k, cs.length = k+k+(if bit then 0 else 1) := by
      obtain ⟨k,hk⟩ := parity
      exact ⟨k, by simpa using (congrArg List.length keys).trans hk⟩
    obtain ⟨k,hk⟩ := odd
    have perm : (cs.flatMap blockRows).Perm rows :=
      (per.flatMap_right blockRows).trans (eq ▸ List.Perm.refl _)
    have hy : (cs.map Prod.fst).head? = some Y := keys.symm ▸ pHd
    have hx : (cs.map Prod.fst).getLast? = some X := keys.symm ▸ pLast
    refine ⟨excursionPath bit cs,?_,?_,excursionPath_adj R sym bit cs (keys.symm ▸ pAdj) valid,
      excursionPath_nodup bit cs (perm.nodup_iff.mpr rowNo),?_⟩
    · rw [excursionPath_head,List.head?_map] at *
      simpa [Option.map_map,Function.comp_def] using congrArg (Option.map (fun x => (bit,x))) hy
    · have flip : flipCount bit cs.length = true := by
        rw [hk]
        cases bit
        · exact flipCount_even true k
        · exact flipCount_even true k
      rw [excursionPath_last,flip]
      rw [List.getLast?_map] at hx
      simpa [Option.map_map,Function.comp_def] using congrArg (Option.map (fun x => (true,x))) hx
    · intro a
      exact (excursionPath_mem bit cs a).trans (perm.mem_iff)

variable {V E : Type} (G : Digraph V E) (r : V) [DecidableEq V]
local notation "Head" => {y : V // y ≠ r}
local notation "Tree" => ParentMap G r
theorem no_aux_bit [DecidableEq E] (bit : Bool)
    (x : {x : V // x ≠ r}) (f e : {e : E // G.head e = x.val})
    (hfe : f ≠ e) (he : G.tail e.val = r)
    (a : ParentMap G r) (rest : List (ParentMap G r))
    (af : a x = f) (uq : (a :: rest).Nodup)
    (covers : ∀ q, q ∈ a :: rest ↔ Valid G r q ∧ q x ≠ e)
    (steps : Adjacent (Exchange G r) (a :: rest))
    (noAux : ∀ q : ParentMap G r, Valid G r q → q x = e →
      Valid G r (replace G r q x f)) :
    GrayFrom G r (origTrack G r x e (bit,a)) := by
  let p := segmentLift (rowFlag G r x f) bit (a :: rest)
  let lift := origTrack G r x e
  have old : ∀ q ∈ a :: rest, q x ≠ e := fun q hq => ((covers q).mp hq).2
  refine ⟨p.map lift, ?_, ?_, ?_, ?_⟩
  · exact nodup_map_mem p lift (nodup_segmentLift _ _ _ uq)
        (fun _ hq _ hr hh => origTrack_inj_on_segment G r x f e (a :: rest) old
          ((mem_segmentLift _ _ _ _).mpr ((mem_segmentLift _ _ _ _).mp hq))
          ((mem_segmentLift _ _ _ _).mpr ((mem_segmentLift _ _ _ _).mp hr)) hh)
  · intro q
    constructor
    · intro hq
      obtain ⟨⟨b, t⟩, ht, rfl⟩ := List.mem_map.mp hq
      have hold := ((mem_segmentLift _ _ _ _).mp ht).1
      cases b
      · exact ((covers t).mp hold).1
      · exact valid_replace_root G r t x e he (((covers t).mp hold).1)
    · intro valid
      by_cases hex : q x = e
      · let z := replace G r q x f
        have hx : z x = f := replace_at G r q x f
        have hz : z ∈ a :: rest := (covers z).mpr
          ⟨noAux q valid hex, fun h => hfe (hx.symm.trans h)⟩
        have hm : (true, z) ∈ p := (mem_segmentLift _ _ _ _).mpr
          ⟨hz, fun _ => (rowFlag_iff G r x f z).mpr hx⟩
        apply List.mem_map.mpr
        refine ⟨(true, z), hm, ?_⟩
        change replace G r (replace G r q x f) x e = q
        rw [← hex]
        exact replace_restore G r q x f
      · have hq : q ∈ a :: rest := (covers q).mpr ⟨valid, hex⟩
        exact List.mem_map.mpr
          ⟨(false, q), (mem_segmentLift _ _ _ _).mpr ⟨hq, by simp⟩, rfl⟩
  · refine adjacent_map_mem lift p (adjacent_segmentLift _ _ _ _ steps) ?_
    intro b hb c hc hh
    have hb := (mem_segmentLift _ _ _ _).mp hb
    have hc := (mem_segmentLift _ _ _ _).mp hc
    exact origTrack_move G r x f e b c hb.2 hc.2 (old b.2 hb.1) (old c.2 hc.1) hh
  · have hp : (p.map lift).head? = some (origTrack G r x e (bit,a)) := by
      rw [List.head?_map]
      change Option.map lift (segmentLift (rowFlag G r x f) bit (a :: rest)).head? =
        some (origTrack G r x e (bit,a))
      rw [segmentLift_head]
      rw [(rowFlag_iff _ _ _ _ _).mpr af]; rfl
    exact hp


variable [DecidableEq E]

theorem arbitrary_front (x : Head) (e f : {d : E // G.head d = x.val}) (ne : f ≠ e)
    (Y X : Tree) (tl : List Tree) (base : DeletionOrder G r x e (Y::tl))
    (all : ∀ t ∈ Y::tl, t x = f)
    (bit : Bool) (path : Gate.Parity (RowEdge G r x f) Y X bit) :
    Front G r x f (Y::tl) bit Y X := by
  classical
  obtain ⟨l,trip,dn,par⟩ := path
  have vy : Fibre G r x f Y := ⟨((base.2.1 _).mp List.mem_cons_self).1,all _ List.mem_cons_self⟩
  obtain ⟨walk,mem⟩ := fibre_unpack G r vy trip
  have sub : ∀ t ∈ l, t ∈ Y::tl := fun t m =>
    (base.2.1 _).mpr ⟨(mem _ m).1,fun e => ne ((mem _ m).2.symm.trans e)⟩
  obtain ⟨p,h,t,ad,no,hm⟩ := anchor_parity bit (Exchange G r) (fun _ _ => exchange_symm G r)
    (Y::tl) l Y X rfl base.2.2 base.1 walk.start walk.finish walk.adj dn sub par
  have allRow : ∀ t ∈ Y::tl, rowFlag G r x f t = true :=
    fun t mt => (rowFlag_iff _ _ _ _ _).mpr (all t mt)
  refine ⟨p,h,t,?_,no,fun a => (hm a).trans ⟨fun m => ⟨m,fun _ => allRow _ m⟩,And.left⟩⟩
  rw [← List.map_id p]
  refine adjacent_map_mem (S := SegmentMove (rowFlag G r x f) (Exchange G r)) id _ ad ?_
  intro i hi j hj edge
  change SegmentMove (rowFlag G r x f) (Exchange G r) i j
  rcases edge with u | u
  · exact Or.inl ⟨u.2,allRow _ ((hm i).mp hi),u.1⟩
  · exact Or.inr ⟨u.2,fun _ _ => u.1⟩

end Knuth.Circle
#print axioms Knuth.Circle.arbitrary_front

