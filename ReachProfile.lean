import ArmShapes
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


def Changed (T u : Tree) (v : V) : Prop :=
  ∃ i : Head, u i ≠ T i ∧ Below G r T i.val v

omit [DecidableEq V] [DecidableEq E] C in
theorem changed_up {u : Tree} {i : Head} (eq : u i = T i) :
    Changed G r T u i.val ↔ Changed G r T u (G.tail (T i).val) := by
  constructor
  · rintro ⟨j,ne,bl⟩
    obtain ⟨k,eq0,prev⟩ := (below_view G r T bl).resolve_left (fun e =>
      ne (by have h : i = j := Subtype.ext e;subst j;exact eq))
    have e0 : k = i := Subtype.ext eq0
    subst k
    exact ⟨j,ne,prev⟩
  · rintro ⟨j,ne,bl⟩
    exact ⟨j,ne,.step i bl⟩

theorem changed_early {u : Tree} (vu : Fibre G r x f u) {v : V} (lo : d v ≤ d x.val) :
    ¬Changed G r T u v := by
  rintro ⟨i,ne,bl⟩
  have lt := Nat.lt_of_le_of_lt lo (C.xb G r)
  have bound := Nat.le_trans ((C.below_before G r lt).mp bl) lo
  exact ne ((C.fixed G r vu bound).trans (C.fixed G r (C.vt G r) bound).symm)

theorem no_u {u : Tree} (up : C.Upper G r u) {v : V} (iu : C.InU G r v) :
    ¬Changed G r T u v := by
  rintro ⟨i,ne,bl⟩
  exact Nat.not_le_of_gt iu.2 (C.afterB G r (up i (Ne.symm ne)) bl)

theorem no_b {u : Tree} (lo : C.Lower G r u) {v : V} (ib : C.InB G r v) :
    ¬Changed G r T u v := by
  rintro ⟨i,ne,bl⟩
  exact Nat.not_le_of_gt (C.afterU G r (lo i (Ne.symm ne)) bl).2 ib

def Hot (u : Tree) (v : V) : Prop :=
  (C.InU G r v ∧ ¬Changed G r T u v) ∨ (C.InB G r v ∧ Changed G r T u v)

noncomputable def pos (s : Nat) (u : Tree) (v : V) : Nat := by
  classical
  exact if d v ≤ d x.val then d v else if C.Hot G r u v then d x.val else s

omit [DecidableEq E] in
theorem pos_lo (s : Nat) (u : Tree) {v : V} (h : d v ≤ d x.val) : C.pos G r s u v = d v := by
  classical
  simp only [pos,if_pos h]

omit [DecidableEq E] in
theorem pos_u (s : Nat) (u : Tree) {v : V} (hi : C.InU G r v) :
    C.pos G r s u v = @ite Nat (Changed G r T u v) (Classical.propDecidable _) s (d x.val) := by
  classical
  have nB : ¬C.InB G r v := Nat.not_le_of_gt hi.2
  simp [pos, Hot,hi,nB,Nat.not_le_of_gt hi.1]

theorem pos_b (s : Nat) (u : Tree) {v : V} (hi : C.InB G r v) :
    C.pos G r s u v = @ite Nat (Changed G r T u v) (Classical.propDecidable _) (d x.val) s := by
  classical
  have nU : ¬C.InU G r v := fun e0 => Nat.not_le_of_gt e0.2 hi
  simp [pos, Hot,hi,nU,Nat.not_le_of_gt (C.past G r (Or.inr hi))]

theorem equal_u (s : Nat) (u : Tree) (vu : Fibre G r x f u)
    {i : Head} (iu : C.InU G r i.val) : C.pos G r s u (G.tail (u i).val) = C.pos G r s u i.val := by
  classical
  rw [C.pos_u G r s u iu]
  by_cases ne : u i ≠ T i
  · have lo := C.u_back G r iu _ ne
    have lu : C.Lower G r u := C.lower_limit G r vu (C.lower_side G r vu iu (Ne.symm ne))
    have hit : Changed G r T u i.val := ⟨i,ne,.refl⟩
    rw [if_pos hit]
    by_cases late : C.InB G r (G.tail (u i).val)
    · rw [C.pos_b G r s u late,if_neg (C.no_b G r lu late)]
    have hp : C.InU G r (G.tail (u i).val) := ⟨Nat.lt_trans iu.1 lo,Nat.lt_of_not_ge late⟩
    rw [C.pos_u G r s u hp,if_pos]
    exact ⟨i,ne,(C.below_before G r hp.2).mpr (Nat.le_of_lt lo)⟩
  have eq := Classical.byContradiction ne
  rw [eq,changed_up G r eq]
  have pred : d (G.tail (T i).val) + 1 = d i.val := by
    rw [C.before G r iu.2];exact C.pred G r i
  by_cases lo : d (G.tail (T i).val) ≤ d x.val
  · rw [C.pos_lo G r s u lo,if_neg (C.changed_early G r vu lo)]
    have := iu.1
    omega
  have h := iu.2
  exact C.pos_u G r s u (v := G.tail (T i).val) ⟨Nat.lt_of_not_ge lo,by omega⟩

theorem equal_b {s : Nat} (an : C.Anchor G r s) (u : Tree) (vu : Fibre G r x f u)
    {i : Head} (ib : C.InB G r i.val) : C.pos G r s u (G.tail (u i).val) = C.pos G r s u i.val := by
  classical
  rw [C.pos_b G r s u ib]
  by_cases ne : u i ≠ T i
  · have up : C.Upper G r u := C.upper_limit G r vu (C.upper_side G r vu ib (Ne.symm ne))
    have hit : Changed G r T u i.val := ⟨i,ne,.refl⟩
    rw [if_pos hit]
    rcases C.b_back G r ib _ ne with iu|⟨jb,lt⟩
    · rw [C.pos_u G r s u iu,if_neg (C.no_u G r up iu)]
    have nr : G.tail (u i).val ≠ r := by
      intro eq;rw [eq] at jb
      have n : d b.val ≤ d r := jb
      rw [C.root G r] at n
      exact Nat.not_le_of_gt (C.positive G r b) n
    have bl := (C.b_ord G r ib (j := ⟨_,nr⟩) jb).mpr (Nat.le_of_lt lt)
    exact (C.pos_b G r s u jb).trans (if_pos (show Changed G r T u _ from ⟨i,ne,bl⟩))
  have eq := Classical.byContradiction ne
  rw [eq,changed_up G r eq]
  rcases an.atB i ib with h|h
  · exact C.pos_b G r s u h
  have low := Nat.le_trans (Nat.le_of_eq h) an.le
  rw [C.pos_lo G r s u low,if_neg (C.changed_early G r vu low),h]

end CutFrame
end Knuth
#print axioms Knuth.CutFrame.equal_u
#print axioms Knuth.CutFrame.equal_b

