import CircleBridge
import CircleDelete
import CircleSplice
set_option autoImplicit false
namespace Knuth.Circle
open Reference
variable {V E : Type} (G : Digraph V E) (r : V) [DecidableEq V]
local notation "Head" => {y : V // y ≠ r}
local notation "Tree" => ParentMap G r
variable (p : ParentMap G r) (x : {y : V // y ≠ r}) (e : {d : E // G.head d = x.val})
local notation "z₀" => G.tail (Subtype.val (p x))
local notation "H" => auxGraph G r z₀
local notation "small" => ParentMap H x.val
local notation "tiny" => {y : V // y ≠ x.val}
local notation "P" => toAux G r x.val z₀ p
local notation "up" => fromAux G r x e z₀
local notation "ι" => (Subtype.mk r (Ne.symm (Subtype.property x)) : {y : V // y ≠ x.val})


variable {vs : List V} {n : Nat} [DecidableEq E]

theorem default_aux (C : Minor G r vs n) (ring : Ring G r p)
    (rt : G.tail e.val = r) (off : ¬Below G r p r x.val) :
    GrayFrom H x.val P := by
  apply path_full H x.val (C.aux G r x e rt z₀) vs C.cov P _ (aux_inj G r p x ring.inj)
  have z := new_root_ray G r p x (ring.all _ _ off (tail_outside G r off))
  have old : Below H x.val P x.val r := .step ι (by rw [aux_bridge]; exact z)
  apply (valid_iff_reach H x.val P).mpr
  intro y
  apply below_reach H x.val P _ Reach.root
  by_cases on : Below G r p r y
  · exact below_trans H x.val P old (lift_before_cut G r p x on (fun q =>
      outside_last G r off q on))
  · exact new_root_ray G r p x (ring.all _ _ off on)

/-- The spanning auxiliary path is completely specified.  Any originally
    chosen entry into the cycle can be re-installed. -/
theorem default_seam (C : Minor G r vs n) (ring : Ring G r p)
    (rt : G.tail e.val = r) (off : ¬ Below G r p r x.val)
    (j : Head) (jx : j ≠ x) (g : {d : E // G.head d = j.val}) (en : Entry G r p j g) :
    Seam G r x e (p x) (replace G r p j g) := by
  have gb := default_aux G r p x e C ring rt off
  have hb := gray_valid H x.val gb
  have y : Below H x.val P r (G.tail g.val) :=
    lift_before_cut G r p x en.2 (fun d => outside_last G r off d en.2)
  have bef := old_avoid G r p x e P y
  have front := new_root_ray G r p x (ring.all _ _ off en.1)
  have endpath : Below H x.val P j.val z₀ := by
      have jr := through_gap G r ring x off
        (t := replace G r p x e) (fun i _ n => replace_away G r p x e i n) (tail_outside G r off)
      have jz' := all_before_tail G r ring.inj x jr (ring.all _ _ off en.1)
      have transfer : ∀ v, Joint G r p (replace G r p x e) j.val v → Below H x.val P j.val v := by
        intro v d
        induction d with
        | refl => exact .refl
        | step i eq _ ih =>
          have io : i.val ≠ x.val := by
            intro h
            have u : i = x := Subtype.ext h
            subst i
            exact entry_ne G r (show Entry G r p x e from ⟨off,by rw [rt]; exact .refl⟩)
              ((replace_at _ _ _ _ _).symm.trans eq)
          let k : tiny := ⟨i.val,io⟩
          apply Below.step k
          rw [aux_tail G r p x p k i.property]
          exact ih
      exact transfer _ jz'
  have a := old_before G r p x e P hb front endpath
  have b := old_before G r p x e P hb endpath .refl
  have match_all : ∀ i, i ≠ x → up P i = p i := by
    intro i ix
    let k : tiny := ⟨i.val,fun h => ix (Subtype.ext h)⟩
    exact (aux_match G r p x e P k i.property).mp rfl
  have ng : up P j ≠ g := fun q => entry_ne G r en (q.symm.trans (match_all j jx))
  obtain ⟨X,hx,xx,mov,xj,same⟩ := repair G r (up P) (aux_valid G r p x e rt P hb) x j jx
    e (p x) (chosen_at_fromAux G r x e z₀ P) g ng bef a b
  have eq : replace G r p j g = X := by
    funext i
    by_cases ij : i = j
    · subst i; exact (replace_at G r p j g).trans xj.symm
    rw [replace_away G r p j g i ij]
    by_cases ix : i = x
    · subst i;exact xx.symm
    · exact (match_all i ix).symm.trans (same i ix ij).symm
  rw [eq]
  obtain ⟨l,nd,cov,adj,hd⟩ := gb
  obtain ⟨tl,rfl⟩ := List.head?_eq_some_iff.mp hd
  exact ⟨hx,xx,P,tl,nd,cov,adj,mov⟩

end Knuth.Circle
#print axioms Knuth.Circle.default_seam

