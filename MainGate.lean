import AllRows
set_option autoImplicit false
namespace Knuth
variable {V E : Type} (G : Digraph V E) (r : V) [DecidableEq V] [DecidableEq E]
local notation "Tree" => ParentMap G r
local notation "Head" => {y : V // y ≠ r}


variable {vs : List V} {n : Nat} {p : List E} {x : {y : V // y ≠ r}}
variable {e f : {d : E // G.head d = x.val}} {Q : List (ParentMap G r)} {Y q T : ParentMap G r}
variable {b : {y : V // y ≠ r}}
namespace CutFrame
variable (C : CutFrame G r vs n p x e f Q Y q T b)
include C
local notation "d" => C.rank G r
local notation "dT" => validDepth G r T (And.left (C.vt G r))


/-- The common spine is a book. Every change of arm modifies only
    thresholds s → t at labels whose tails are currently hot. -/
noncomputable def mainBook (s : Nat) : SpineBook G r where
  base := T
  rank := fun i => d i.val
  thresh := fun _ g =>
    if G.tail g.val = r then none
    else some (if d (G.tail g.val) ≤ d x.val then d (G.tail g.val) else s)

noncomputable def hotTag (u : Tree) (z : E) : Bool := by
  classical
  exact decide (C.Hot G r u (G.tail z))

omit [DecidableEq E] in
theorem hot_iff (u : Tree) (z : E) :
    C.hotTag G r u z = true ↔ C.Hot G r u (G.tail z) := by
  classical
  simp [hotTag]

theorem hot_past {u : Tree} {v : V} (h : C.Hot G r u v) : d x.val < d v :=
  C.past G r (h.imp And.left And.left)

theorem main_gate {s : Nat} (an : C.Anchor G r s) :
    (C.mainBook G r s).Gate (C.main G r) x e s (d x.val) := by
  refine ⟨labels_listed G r C.split.fail.reduced C.split.fail.bound,
    C.coord_sorted G r _ _,fun i m => ⟨C.positive G r _,(C.in_main G r _).mp m⟩,
    (C.in_main G r _).mpr (Nat.le_refl _),rfl,an.le,
    fun eq => C.split.neq G r ((C.vt G r).2.symm.trans eq.symm),?_,?_⟩
  · simp [mainBook,C.split.root]
  intro i im g ne free
  have gr : G.tail g.val = r := by
    by_cases h : G.tail g.val = r
    · exact h
    simp [mainBook,h] at free
  have ix : i = x := by
    apply Classical.byContradiction
    intro ix
    have hi := (C.in_main G r _).mp im
    have lt := C.positive G r i
    rcases C.main_nondefault G r an hi ix g ne with ⟨h,_⟩|⟨_,h⟩ <;>
      rw [gr,C.root G r] at h <;> omega
  subst i
  exact ⟨rfl,congrArg Subtype.val
    (C.split.fail.reduced.simple _ g e (gr.trans C.split.root.symm))⟩

theorem main_eligible {s : Nat} (an : C.Anchor G r s) (u : Tree) :
    (C.mainBook G r s).Eligible (C.main G r) s (C.hotTag G r u) := by
  intro i im g tag
  have lt := C.hot_past G r ((C.hot_iff G r _ _).mp tag)
  have nr : G.tail g.val ≠ r := by intro eq;rw [eq,C.root G r] at lt;omega
  have hi := (C.in_main G r _).mp im
  have ne : g ≠ T i := by
    intro eq;rw [eq,C.fixed G r (C.vt G r) hi] at lt
    have := C.pred G r i;omega
  have ix : i ≠ x := by
    intro eq;subst i
    rcases C.binary G r g with a|a
    · exact nr ((congrArg G.tail (congrArg Subtype.val a)).trans C.split.root)
    · exact ne (a.trans (C.vt G r).2.symm)
  rcases C.main_nondefault G r an hi ix g ne with ⟨_,le⟩|⟨lo,_⟩
  · exact False.elim (Nat.not_le_of_gt lt le)
  exact ⟨lo,by simp only [mainBook,if_neg nr,if_neg (Nat.not_le_of_gt lt)]⟩

theorem main_model {s : Nat} (u : Tree) (vu : Fibre G r x f u) :
    IsModel ((C.mainBook G r s).raised (C.hotTag G r u) (d x.val)) u
      (C.main G r) (C.pos G r s u) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro i im
    have hi := (C.in_main G r _).mp im
    exact (C.fixed G r (C.vt G r) hi).trans (C.fixed G r vu hi).symm
  · intro i im
    exact (C.pos_lo G r s u ((C.in_main G r _).mp im)).symm
  intro i _ g
  by_cases hot : C.Hot G r u (G.tail g.val)
  · have lt := C.hot_past G r hot
    have nr : G.tail g.val ≠ r := by intro eq;rw [eq,C.root G r] at lt;omega
    simp only [SpineBook.raised,if_pos ((C.hot_iff G r _ _).mpr hot),
      if_neg nr,pos,if_neg (Nat.not_le_of_gt lt),if_pos hot]
  have tag : C.hotTag G r u g.val ≠ true := fun h => hot ((C.hot_iff G r _ _).mp h)
  simp only [SpineBook.raised,if_neg tag,mainBook,pos,if_neg hot]

theorem main_legal {s : Nat} (an : C.Anchor G r s) {u : Tree} (vu : Fibre G r x f u) (a : Tree) :
    ((C.mainBook G r s).raised (C.hotTag G r u) (d x.val)).Legal (C.main G r) a ↔
      On G r T (C.main G r) a ∧ Valid G r (graft u (C.main G r) a) := by
  have back : NoShortcut G r u (C.main G r) (C.pos G r s u) := by
    intro i im g ne nr
    by_cases ix : i = x
    · subst i
      rcases C.binary G r g with h|h
      · exact False.elim (nr ((congrArg G.tail (congrArg Subtype.val h)).trans C.split.root))
      · exact False.elim (ne (h.trans vu.2.symm))
    rw [C.pos_lo G r s u ((C.in_main G r _).mp im)]
    exact C.main_back G r an vu im g ne ix
  exact model_iff _ _ _ _ (C.main_layer G r an _ vu) back (C.main_model G r u vu) _

end CutFrame
end Knuth
#print axioms Knuth.CutFrame.main_gate
#print axioms Knuth.CutFrame.main_legal

