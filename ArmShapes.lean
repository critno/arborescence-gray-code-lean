import ArmSides
import Restricted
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


theorem avoid_low {i : Head} {w : V} (lo : d w < d i.val) (hi : d i.val ≤ d b.val) :
    Avoid G r T i w := by
  rcases reach_avoid_or_below G r T i ((valid_iff_reach G r T).mp (C.vt G r).1 w) with av|bl
  · exact av
  exact (Nat.not_le_of_gt lo ((C.below_before G r (Nat.lt_of_lt_of_le lo hi)).mp bl)).elim

/-- Any non-default label into U points later along Y, possibly into B. -/
theorem u_back {i : Head} (iu : C.InU G r i.val)
    (g : {e : E // G.head e = i.val}) (ne : g ≠ T i) :
    d i.val < d (G.tail g.val) := by
  have ng : d i.val ≠ d (G.tail g.val) := fun eq =>
    (reduced_ne G r C.split.fail.reduced g.val).2 (g.property.trans (C.inj G r eq))
  apply Nat.lt_of_not_ge
  intro le
  have lt := Nat.lt_of_le_of_ne le (Ne.symm ng)
  have safe := C.avoid_low G r lt (Nat.le_of_lt iu.2)
  have bb := C.direct_u G r iu _ (Ne.symm ne) safe (j := b) (Nat.le_refl _)
  have h := Nat.lt_trans lt iu.2
  exact Nat.not_le_of_gt h ((C.below_before G r h).mp bb)

theorem afterB {i : Head} (ib : C.InB G r i.val) {v : V} (bl : Below G r T i.val v) :
    C.InB G r v := by
  apply Nat.le_of_not_gt
  intro lt
  exact Nat.not_le_of_gt lt (Nat.le_trans ib ((C.below_before G r lt).mp bl))

theorem afterU {i : Head} (iu : C.InU G r i.val) {v : V} (bl : Below G r T i.val v) :
    C.InU G r v := by
  have early : d v < d b.val := by
    apply Nat.lt_of_not_ge
    intro ib
    have nr : v ≠ r := by
      intro eq;subst v;rw [C.root G r] at ib
      exact Nat.not_le_of_gt (C.positive G r b) ib
    exact (C.apart G r iu (j := ⟨v,nr⟩) ib).1 bl
  exact ⟨Nat.lt_of_lt_of_le iu.1 ((C.below_before G r early).mp bl),early⟩

theorem b_back {i : Head} (ib : C.InB G r i.val)
    (g : {e : E // G.head e = i.val}) (ne : g ≠ T i) :
    C.InU G r (G.tail g.val) ∨
      (C.InB G r (G.tail g.val) ∧ dT i.val < dT (G.tail g.val)) := by
  rcases reach_avoid_or_below G r T i ((valid_iff_reach G r T).mp (C.vt G r).1 (G.tail g.val))
    with av|bl
  · obtain ⟨j,_,ju⟩ := C.mid_head G r
    exact Or.inl (C.afterU G r ju (C.direct_b G r ib g (Ne.symm ne) av ju))
  have lt := descendant_depth_eq G r T (C.vt G r).1 bl
  exact Or.inr ⟨C.afterB G r ib bl,Nat.lt_of_le_of_ne lt.1 (fun eq =>
    (reduced_ne G r C.split.fail.reduced g.val).2 (g.property.trans (lt.2 eq)))⟩

theorem b_ord {i j : Head} (ib : C.InB G r i.val) (jb : C.InB G r j.val) :
    Below G r T i.val j.val ↔ dT i.val ≤ dT j.val := by
  refine ⟨fun h => (descendant_depth_eq G r T (C.vt G r).1 h).1,?_⟩
  intro le
  obtain ⟨_,_,top⟩ := C.b_tip G r
  rcases ancestors_compare G r T (top i ib) (top j jb) with h|h
  · exact h
  have t := descendant_depth_eq G r T (C.vt G r).1 h
  have e0 := t.2 (Nat.le_antisymm t.1 le)
  rw [e0];exact .refl

theorem b_parent {i : Head} (ib : C.InB G r i.val) :
    d (G.tail (T i).val) ≤ d x.val ∨ C.InB G r (G.tail (T i).val) := by
  by_cases le : d (G.tail (T i).val) ≤ d x.val
  · exact Or.inl le
  right
  apply Nat.le_of_not_gt
  intro lt
  have nr : G.tail (T i).val ≠ r := by intro e0;rw [e0,C.root G r] at le;omega
  exact (C.apart G r (i := ⟨_,nr⟩) ⟨Nat.lt_of_not_ge le,lt⟩ ib).1 (.step i .refl)

structure Anchor (s : Nat) : Prop where
  le : s ≤ d x.val
  atB : ∀ i : Head, C.InB G r i.val → C.InB G r (G.tail (T i).val) ∨ d (G.tail (T i).val) = s

theorem anchor : ∃ s, C.Anchor G r s := by
  let P := fun k => ∃ i : Head, C.InB G r i.val ∧ dT i.val = k
  obtain ⟨_,⟨j,jb,rfl⟩,least⟩ := least_nat_witness P (dT b.val) ⟨b,Nat.le_refl _,rfl⟩
  have par := validDepth_pred G r T (C.vt G r).1 j
  have lo : d (G.tail (T j).val) ≤ d x.val := by
    rcases C.b_parent G r jb with h|h
    · exact h
    have nr : G.tail (T j).val ≠ r := by
      intro e0
      have vt : d b.val ≤ d (G.tail (T j).val) := h
      rw [e0,C.root G r] at vt
      exact Nat.not_le_of_gt (C.positive G r b) vt
    have hit := least _ ⟨⟨_,nr⟩,h,rfl⟩
    change dT j.val ≤ dT (G.tail (T j).val) at hit
    omega
  refine ⟨_,lo,?_⟩
  intro i ib
  by_cases eq : i = j
  · subst i;exact Or.inr rfl
  have anc := (C.b_ord G r jb ib).mpr (least _ ⟨i,ib,rfl⟩)
  obtain ⟨k,eq0,bk⟩ := (below_view G r T anc).resolve_left (fun e => eq (Subtype.ext e))
  have eq' : k = i := Subtype.ext eq0
  subst k
  exact Or.inl (C.afterB G r jb bk)

end CutFrame
end Knuth
#print axioms Knuth.CutFrame.anchor

