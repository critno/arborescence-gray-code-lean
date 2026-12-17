import Codebook
import TwoCases
set_option autoImplicit false
namespace Knuth
variable {V E : Type} (G : Digraph V E) (r : V) [DecidableEq V] [DecidableEq E]
local notation "Tree" => ParentMap G r
local notation "Head" => {y : V // y ≠ r}


omit [DecidableEq E] in
theorem graft_step (U W : Tree) (I : List Head) (v : Head) (t : Tree)
    (off : v ∉ I) (step : FlipAt G r U W v) :
    Exchange G r (graft U I t) (graft W I t) := by
  refine ⟨v,?_,?_⟩
  · simp only [graft,if_neg off]
    exact fun h => step.diff (Subtype.ext h)
  · intro j jv
    simp only [graft,step.same _ jv]

omit [DecidableEq V] [DecidableEq E] in
theorem deck_identify {p : List E} {a b : Head} {Y X q : Tree} (T : TwoOutside G r p Y X q a b)
    (i j : Deck) (ha : deckTree G r Y X q i a = deckTree G r Y X q j a)
    (hb : deckTree G r Y X q i b = deckTree G r Y X q j b) : i = j := by
  have xa := T.left.diff
  have xb := T.right.diff
  have qa := T.right.same a T.ab
  have yb := T.left.same b (Ne.symm T.ab)
  cases i <;> cases j <;> simp only [deckTree,← qa,← yb] at ha hb
    <;> first | rfl | exact False.elim (xa ha) | exact False.elim (xb hb)
              | exact False.elim (xa ha.symm) | exact False.elim (xb hb.symm)

omit [DecidableEq E] in
theorem deck_move {p : List E} {a b : Head} {Y X q : Tree} (T : TwoOutside G r p Y X q a b)
    (i j : Deck) (h : Deck.Edge i j) (t : Tree) :
    Exchange G r (graft (deckTree G r Y X q i) (spine G r p) t)
      (graft (deckTree G r Y X q j) (spine G r p) t) := by
  have m₁ : a ∉ spine G r p := fun m => ((T.off _).mpr (Or.inl rfl)) ((spine_mem G r _ _).mp m)
  have m₂ : b ∉ spine G r p := fun m => ((T.off _).mpr (Or.inr rfl)) ((spine_mem G r _ _).mp m)
  have sa := graft_step G r _ _ _ _ t m₁ T.left
  have sb := graft_step G r _ _ _ _ t m₂ T.right
  rcases h with ⟨ne,h|h⟩
  · subst i
    cases j with
    | low => exact sb
    | mid => contradiction
    | high => exact sa
  · subst j
    cases i with
    | low => exact exchange_symm G r sb
    | mid => contradiction
    | high => exact exchange_symm G r sa

variable {vs : List V} {n : Nat} {p : List E} {x : {y : V // y ≠ r}}
variable {e f : {d : E // G.head d = x.val}} {Y X q : ParentMap G r}
namespace ThreeRows
variable (B : ThreeRows G r vs n p x e f Y X q)
include B

theorem off_project {a b : Head} (T : TwoOutside G r p Y X q a b)
    (t : Tree) (v : Valid G r t) :
    ∃ d, On G r (deckTree G r Y X q d) (spine G r p) t := by
  have bins := B.outer_binary G r T
  have cross := B.outer_sources G r T
  suffices h : ∃ d, t a = deckTree G r Y X q d a ∧ t b = deckTree G r Y X q d b by
    obtain ⟨d,ea,eb⟩ := h
    refine ⟨d,?_⟩
    intro i ne
    apply (spine_mem G r i p).mpr
    apply Classical.byContradiction
    intro off
    rcases (T.off i).mp off with eq|eq
    · subst i;exact ne ea
    · subst i;exact ne eb
  rcases bins.1 (t a) with la|la <;> rcases bins.2 (t b) with lb|lb
  · exact ⟨.mid,la,lb⟩
  · exact ⟨.low,la.trans (T.right.same a T.ab),lb⟩
  · exact ⟨.high,la,lb.trans (T.left.same b (Ne.symm T.ab))⟩
  have da := validDepth_pred G r t v a
  have db := validDepth_pred G r t v b
  rw [la,cross.1] at da
  rw [lb,cross.2] at db
  omega

theorem build_decks {a b : Head} (T : TwoOutside G r p Y X q a b)
    (st : validDepth G r X B.cut.1 (G.tail (X a).val) ≤
      validDepth G r X B.cut.1 (G.tail (X b).val)) :
    ∃ l, ListsAll G r p l := by
  let I := spine G r p
  let U := deckTree G r Y X q
  let F : Deck × Tree → Tree := fun z => graft (U z.1) I z.2
  obtain ⟨o,nd,ad,mem,d,hd⟩ := B.list_decks G r T st
  refine ⟨o.map F,?_,?_,?_,?_⟩
  · refine nodup_map_mem _ _ nd ?_
    rintro ⟨i,u⟩ hi ⟨j,v⟩ hj eq
    have outside : ∀ h : Head, h.val ∉ p.map G.head → U i h = U j h := by
      intro h off
      have no : h ∉ I := fun m => off ((spine_mem G r _ _).mp m)
      simpa only [F,graft,if_neg no] using congrFun eq h
    have same := deck_identify G r T i j (outside a ((T.off _).mpr (Or.inl rfl)))
      (outside b ((T.off _).mpr (Or.inr rfl)))
    have back := congrArg (graft X I) eq
    change graft X I (graft (U i) I u) = graft X I (graft (U j) I v) at back
    rw [graft_back _ _ _ _ ((mem i u).mp hi).1,graft_back _ _ _ _ ((mem j v).mp hj).1] at back
    exact Prod.ext same back
  · intro t
    rw [List.mem_map]
    constructor
    · rintro ⟨⟨i,u⟩,hit,rfl⟩
      exact ((mem _ _).mp hit).2
    · intro v
      obtain ⟨i,oi⟩ := B.off_project G r T t v
      have back := graft_back (U i) X I t oi
      exact ⟨(i,graft X I t),(mem _ _).mpr ⟨graft_on _ _ _,by rw [back];exact v⟩,back⟩
  · refine adjacent_map_mem _ _ ad ?_
    rintro ⟨i,u⟩ hi ⟨j,v⟩ hj h
    rcases h with ⟨edge,eq⟩|⟨eq,ex⟩
    · change u = v at eq
      subst v;exact deck_move G r T _ _ edge _
    · change i = j at eq
      subst j
      exact graft_flip X _ I u v ((mem _ _).mp hi).1 ((mem _ _).mp hj).1 ex
  · obtain ⟨l,eq⟩ := List.head?_eq_some_iff.mp hd
    rw [eq,List.map_cons]
    refine ⟨_,_,rfl,?_⟩
    have path := B.fixed _ B.cut.1 B.cut.2.1
    intro g gm
    obtain ⟨i,rfl⟩ := path g gm
    have m : i ∈ I := (spine_mem G r _ _).mpr (List.mem_map.mpr ⟨_,gm,(X i).property⟩)
    exact ⟨i,by simp only [F,graft,if_pos m]⟩

omit [DecidableEq E] in
theorem reversed : ThreeRows G r vs n p x e f q X Y := by
  have sel := B.fixed _ (B.split.valid_last G r) B.split.last
  obtain ⟨v,h,xy,qx,no⟩ := B.cut
  exact ⟨B.split.reverse_if_allowed G r sel,B.term,B.fixed,B.binary,B.joinable,
    v,h,Ne.symm qx,Ne.symm xy,fun path => no (bypass_symm G r path)⟩

/-- A failed deletion split cannot be the three-row obstruction. -/
theorem impossible {a b : Head} (T : TwoOutside G r p Y X q a b) : False := by
  let dep := validDepth G r X B.cut.1
  apply B.split.fail.bad
  rcases Nat.le_total (dep (G.tail (X a).val)) (dep (G.tail (X b).val)) with h|h
  · exact B.build_decks G r T h
  have TR : TwoOutside G r p q X Y b a :=
    ⟨Ne.symm T.ab,fun h => (T.off h).trans or_comm,T.right,T.left⟩
  exact (B.reversed G r).build_decks G r TR h

end ThreeRows

theorem induction_spanning
    (span : ∀ (U F : Type) [DecidableEq U] [DecidableEq F] (D : Digraph U F) (s : U)
      (vs : List U) (n : Nat) (p : List F) (x : {y // y ≠ s}) (e f : {d // D.head d = x.val})
      (Q : List (ParentMap D s)) (Y q : ParentMap D s),
      FailureSplit D s vs n p x e f Q Y q → IsSpanning D s p → False) : GeneralKnuth :=
  induction_spanning_or_three span (fun _ _ _ _ D s _ _ _ _ _ _ _ _ _ _ _ B T =>
    ThreeRows.impossible D s B T)
end Knuth
#print axioms Knuth.ThreeRows.impossible
#print axioms Knuth.induction_spanning

