import CircleLight
set_option autoImplicit false
namespace Knuth
open Circle Reference
variable {V E : Type} (G : Digraph V E) (r : V) [DecidableEq V] [DecidableEq E]
local notation "Tree" => ParentMap G r
local notation "Head" => {y : V // y ≠ r}
variable {vs : List V} {n : Nat} {p : List E} {x : {y : V // y ≠ r}}
variable {e f : {d : E // G.head d = x.val}} {Q : List (ParentMap G r)} {Y q : ParentMap G r}
namespace FailureSplit
variable (B : FailureSplit G r vs n p x e f Q Y q)
include B


def _root_.Knuth.Circle.ParityLaw : Prop :=
  ∀ (U F : Type) [DecidableEq U] [DecidableEq F] (D : Digraph U F) (s : U)
    (ws : List U) (m : Nat) (t : ParentMap D s), Minor D s ws m → Ring D s t → Goal D s t

theorem light_from (law : ParityLaw)
    (sp : IsSpanning G r p) (lt : ¬ Heavy G r Y x) : False := by
  have hy := B.valid_first G r
  obtain ⟨m,w,_,_⟩ := B.fail.maximal
  have inj := chain_injective G r Y hy m (fun i => path_heads_above G r Y w B.path i (sp i))
  have ring := from_spine G r Y x hy inj lt
  let z := G.tail (Y x).val
  let D := auxGraph G r z
  have ne : Y x ≠ e := fun eq => B.neq G r (B.first.symm.trans eq)
  have live : ∃ b, Valid D x.val b := (B.auxiliary G r (Y x) ne).2
  have bd := tree_bound_drop G r D x.val B.fail.bound
    (fromAux G r x e z) (fun _ _ _ _ => fromAux_injective G r x e z)
    (fromAux_valid_of_valid G r x e B.root z) Y hy (by
      intro a _ eq
      exact ne ((congrFun eq x).symm.trans (chosen_at_fromAux G r x e z a)))
  have smaller : SmallerA (vs.length + (n-1) + 1) := by
    have pos := tree_bound_pos G r B.fail.bound Y hy
    rw [show vs.length + (n-1) + 1 = vs.length+n by omega]
    exact B.fail.smaller
  have minor : Minor D x.val vs (n-1) := ⟨B.fail.nd,B.fail.cover,bd,smaller,live⟩
  have goal := law _ _ _ _ _ _ _ minor ring
  obtain ⟨X,seam,ys,nd,cov,ev⟩ := light_seam G r Y x e B.root hy ring goal
  rw [B.first] at seam
  exact B.no_even_diff G r X seam ys nd cov ev

end FailureSplit
end Knuth
#print axioms Knuth.FailureSplit.light_from

