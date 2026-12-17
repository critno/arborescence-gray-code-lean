import CircleBinary
import CircleProduct
set_option autoImplicit false
namespace Knuth.Circle
open Reference
variable {V E : Type} (G : Digraph V E) (r : V)
local notation "Head" => {y : V // y ≠ r}
local notation "Tree" => ParentMap G r

variable [DecidableEq V] [DecidableEq E]
variable {vs : List V} {n : Nat} (p : ParentMap G r)

/-- When all entrances have the same head j, the other cycle coordinates
    form a one-entry component. Independent anchored slices can be composed
    by the reflected Cartesian product. -/
theorem unique_case (C : Minor G r vs n) (ring : Ring G r p)
    (few : ¬ Several G r p) : Goal G r p := by
  classical
  obtain ⟨j,h⟩ := Classical.not_forall.mp few
  have sole : ∀ i : Head, ∀ d, Entry G r p i d → i = j :=
    fun i d en => Classical.byContradiction (fun ij => h ⟨i,ij,d,en⟩)
  obtain ⟨k,g,en⟩ := entry_exists G r C ring
  have kj := sole k g en
  subst k
  let s := fun i : Head => (¬ Below G r p r i.val) ∧ i ≠ j
  have one : Closed G r s j := by
    refine ⟨fun z => z.2 rfl,?_⟩
    intro i hi d
    let y := G.tail d.val
    have off : ¬ Below G r p r y := fun ok => hi.2 (sole i d ⟨hi.1,ok⟩)
    have nr : y ≠ r := by intro e; exact off (by rw [e];exact .refl)
    by_cases hj : y = j.val
    · exact Or.inl hj
    exact Or.inr ⟨⟨y,nr⟩,⟨off,fun e => hj (congrArg Subtype.val e)⟩,rfl⟩
  let a := replace G r p j g
  obtain ⟨va,bef⟩ := full_tree G r ring j g en
  obtain ⟨v,endR,last⟩ := last_on_ray G r p ring.inj vs C.cov
  obtain ⟨A,l,left,pin⟩ := slice_at G r C a va (fun i => ¬s i) (G.tail (p j).val)
  obtain ⟨B,t,right,tip⟩ := slice_at G r C a va s v
  let z := mix G r s A B
  have gr : GrayFrom G r z := product G r s a j one va A B l t left right
  obtain ⟨i,zt⟩ := reachable_gap G r ((valid_iff_reach G r z).mp (gray_valid G r gr)) ring
  have ij := sole i _ zt
  subst i
  refine optimal_goal G r C z gr j zt ?_
  intro k kj
  have ak : a k = p k := replace_away G r p j g k kj
  by_cases on : Below G r p r k.val
  · have use : ¬ s k := fun m => m.1 on
    have b : Below G r a k.val v := replace_path G r en endR (last _ on)
    exact (outside G r s A B k use).trans ((tip k b).trans ak)
  · exact (inside G r s A B k ⟨on,kj⟩).trans ((pin k (bef k on)).trans ak)

end Knuth.Circle
#print axioms Knuth.Circle.unique_case

