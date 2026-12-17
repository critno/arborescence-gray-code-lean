import BinaryFrame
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


noncomputable def blevel (s : Nat) (v : V) :=
  if d b.val ≤ d v then dT v - s else 0

noncomputable def bbook (s : Nat) := Layer.restricted T (C.blevel G r s) (fun _ => true)

theorem b_positive {s : Nat} (an : C.Anchor G r s) {v : V} (ib : C.InB G r v) :
    s < dT v := by
  have h := (valid_iff_reach G r T).mp (C.vt G r).1 v
  induction h with
  | root =>
    have := C.past G r (Or.inr ib)
    rw [C.root G r] at this;omega
  | step i _ ih =>
    have step := validDepth_pred G r T (C.vt G r).1 i
    rcases an.atB i ib with bp|p
    · have := ih bp;omega
    have h := C.rank_before G r (v := G.tail (T i).val)
      (by have := an.le;have := C.xb G r;omega)
    omega

theorem b_layer {s : Nat} (an : C.Anchor G r s)
    {I : List Head} (mem : ∀ i, i ∈ I ↔ C.InB G r i.val) :
    Layer G r T I (C.blevel G r s) := by
  refine ⟨(C.vt G r).1,?_,?_,?_,?_⟩
  · simp only [blevel,C.root G r,if_neg (Nat.not_le_of_gt (C.positive G r b))]
  · intro i mi j mj eq
    have ib := (mem i).mp mi
    have jb := (mem j).mp mj
    have di := C.b_positive G r an ib
    have dj := C.b_positive G r an jb
    simp only [blevel,if_pos (show d b.val ≤ d i.val from ib),
      if_pos (show d b.val ≤ d j.val from jb)] at eq
    have e0 : dT i.val = dT j.val := by omega
    exact Subtype.ext ((descendant_depth_eq G r T (C.vt G r).1
      ((C.b_ord G r ib jb).mpr (Nat.le_of_eq e0))).2 e0)
  · intro i mi
    have ib := (mem i).mp mi
    have step := validDepth_pred G r T (C.vt G r).1 i
    simp only [blevel,if_pos (show d b.val ≤ d i.val from ib)]
    rcases an.atB i ib with bp|p
    · rw [if_pos (show d b.val ≤ d (G.tail (T i).val) from bp)]
      have := C.b_positive G r an bp;omega
    have lt : d (G.tail (T i).val) < d b.val := by have := an.le;have := C.xb G r;omega
    rw [if_neg (Nat.not_le_of_gt lt)]
    have := C.rank_before G r lt;omega
  · intro i mi
    have lo : ¬ d b.val ≤ d i.val := fun h => mi ((mem i).mpr h)
    have lt : d (G.tail (T i).val) < d b.val := by
      rw [C.before G r (Nat.lt_of_not_ge lo)]
      have := C.pred G r i;omega
    simp only [blevel,if_neg lo,if_neg (Nat.not_le_of_gt lt)]

theorem b_legal {s : Nat} (an : C.Anchor G r s)
    {I : List Head} (mem : ∀ i, i ∈ I ↔ C.InB G r i.val) (u : Tree) :
    (C.bbook G r s).Legal I u ↔ Fibre G r x f u ∧ C.Upper G r u := by
  have back : ∀ i ∈ I, ∀ g : {g : E // G.head g = i.val},
      g ≠ T i → true = true → C.blevel G r s (G.tail g.val) ≠ 0 →
      C.blevel G r s i.val ≤ C.blevel G r s (G.tail g.val) := by
    intro i mi g ne _ nz
    have ib := (mem i).mp mi
    rcases C.b_back G r ib g ne with iu|⟨jb,lt⟩
    · exact False.elim (nz (if_neg (Nat.not_le_of_gt iu.2)))
    simp only [blevel,if_pos (show d b.val ≤ d i.val from ib),
      if_pos (show d b.val ≤ d (G.tail g.val) from jb)]
    omega
  rw [bbook,(C.b_layer G r an mem).restricted_iff _ back]
  constructor
  · rintro ⟨off,v,_⟩
    have up : C.Upper G r u := fun i ne => (mem i).mp (off i (Ne.symm ne))
    have tx : T x = u x := Classical.byContradiction fun h =>
      Nat.not_le_of_gt (C.xb G r) (up x h)
    exact ⟨⟨v,tx.symm.trans (C.vt G r).2⟩,up⟩
  · rintro ⟨⟨v,_⟩,up⟩
    exact ⟨fun i ne => (mem i).mpr (up i (Ne.symm ne)),v,fun _ _ => rfl⟩

theorem b_order {s : Nat} (an : C.Anchor G r s) :
    ∃ I L, (∀ i, i ∈ I ↔ C.InB G r i.val) ∧ (C.bbook G r s).Order I L := by
  obtain ⟨z,_,tip⟩ := C.b_tip G r
  obtain ⟨l,w,sel,_⟩ := selected_root_path G r T (C.vt G r).1 z.val
  let I := (spine G r l).filter fun i => decide (d b.val ≤ d i.val)
  have mem : ∀ i, i ∈ I ↔ C.InB G r i.val := by
    intro i
    rw [List.mem_filter,spine_mem]
    unfold InB
    exact ⟨fun h => of_decide_eq_true h.2,fun h =>
      ⟨on_selected_walk G r T i w sel (tip i h),decide_eq_true (show d b.val ≤ d i.val from h)⟩⟩
  have sorted : I.Pairwise (fun i j => (C.bbook G r s).rank i < (C.bbook G r s).rank j) := by
    have line : I.Pairwise (fun i j => dT i.val < dT j.val) :=
      List.Pairwise.filter _ (spine_sorted G r T (C.vt G r).1 w sel).1
    apply List.Pairwise.imp_of_mem _ line
    intro i j mi mj lt
    have di := C.b_positive G r an ((mem i).mp mi)
    simp only [bbook,Layer.restricted,blevel,if_pos (show d b.val ≤ d i.val from (mem i).mp mi),
      if_pos (show d b.val ≤ d j.val from (mem j).mp mj)]
    omega
  obtain ⟨L,or⟩ := SpineBook.chain_order _ (labels_listed G r C.split.fail.reduced
    C.split.fail.bound) I sorted
  exact ⟨I,L,mem,or⟩

end CutFrame
end Knuth
#print axioms Knuth.CutFrame.b_order
#print axioms Knuth.CutFrame.b_legal

