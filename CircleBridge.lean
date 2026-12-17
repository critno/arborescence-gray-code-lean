import CircleTools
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


theorem old_root_ray (hp : Valid G r p) {y : V} (d : Below H x.val P x.val y) :
    Below G r p x.val y := by
  induction d with
  | refl => exact .refl
  | step i d ih =>
    by_cases ir : i.val = r
    · have eq : i = ι := Subtype.ext ir
      subst i
      rw [aux_bridge G r p x P] at ih
      exact False.elim (no_return G r p hp x ih)
    · rw [aux_tail G r p x p i ir] at ih
      exact .step ⟨i.val,ir⟩ ih

theorem new_root_ray {y : V} (d : Below G r p x.val y) :
    Below H x.val P x.val y := by
  induction d with
  | refl => exact .refl
  | step i d ih =>
    by_cases eq : i = x
    · subst i; exact .refl
    · let j : tiny := ⟨i.val,fun e => eq (Subtype.ext e)⟩
      apply Below.step j
      rw [aux_tail G r p x p j i.property]
      exact ih

theorem lift_before_cut {u y : V} (d : Below G r p u y)
    (ny : ¬Below G r p x.val y) : Below H x.val P u y := by
  induction d with
  | refl => exact .refl
  | step i d ih =>
    have ne : i.val ≠ x.val := by
      intro h; apply ny; rw [h]; exact .refl
    let j : tiny := ⟨i.val,ne⟩
    apply Below.step j
    rw [aux_tail G r p x p j i.property]
    exact ih (fun q => ny (.step i q))

theorem prefix_is_cycle (hp : Valid G r p) (inj : Injective G r p)
    {y : V} (d : ¬Below H x.val P x.val y) :
    Below H x.val P r y ∧ Below H x.val P y r := by
  have prior : ¬ Below G r p x.val y := fun q => d (new_root_ray G r p x q)
  have xy := (forward_any G r inj (valid_below G r p hp x.val)
    (valid_below G r p hp y)).resolve_left prior
  have ne : x.val ≠ y := by rintro rfl; exact prior .refl
  have seg := strip_below G r x xy ne
  have old := lift_before_cut G r p x seg (no_return G r p hp x)
  refine ⟨lift_before_cut G r p x (valid_below G r p hp y) prior,.step ι ?_⟩
  rw [aux_bridge G r p x P]
  exact old

theorem not_rich (j : Head) (not : ¬Rich G r j)
    (a b : {d : E // G.head d = j.val}) (ha : a ≠ p j) (hb : b ≠ p j) : a = b := by
  classical
  apply Classical.byContradiction
  intro ne
  apply not
  intro c d
  by_cases pc : p j = c
  · subst c
    by_cases ad : a = d
    · subst d; exact ⟨b,hb,Ne.symm ne⟩
    · exact ⟨a,ha,ad⟩
  by_cases pd : p j = d
  · subst d
    by_cases ac : a = c
    · subst c; exact ⟨b,Ne.symm ne,hb⟩
    · exact ⟨a,ac,ha⟩
  exact ⟨p j,pc,pd⟩

theorem from_spine (hp : Valid G r p) (inj : Injective G r p) (light : ¬ Heavy G r p x) :
    Ring H x.val P := by
  have off : ¬ Below H x.val P x.val r :=
    fun h => x.property (end_root G r p (old_root_ray G r p x hp h))
  refine ⟨aux_inj G r p x inj,⟨r,off⟩,?_,?_⟩
  · intro y z ny nz
    exact below_trans H x.val P (prefix_is_cycle G r p x hp inj ny).2
      (prefix_is_cycle G r p x hp inj nz).1
  · intro i reach a b ha hb
    let t := replace H x.val P i a
    let u := replace H x.val P i b
    have ht : t i = a := replace_at _ _ _ _ _
    have hu : u i = b := replace_at _ _ _ _ _
    have na : t i ≠ P i := fun eq => ha (ht.symm.trans eq)
    have nb : u i ≠ P i := fun eq => hb (hu.symm.trans eq)
    have ir := aux_gap_old G r p x t i na
    let j : Head := ⟨i.val,ir⟩
    have ix : ¬Below G r p j.val x.val := by
      intro past
      have seg := strip_below G r x past (Ne.symm i.property)
      exact no_return G r p hp x (below_trans G r p (old_root_ray G r p x hp reach) seg)
    have eq := not_rich G r p j (fun h => light ⟨j,ix,h⟩) _ _
      (mt (aux_match G r p x (p x) t i ir).mpr na)
      (mt (aux_match G r p x (p x) u i ir).mpr nb)
    exact ht.symm.trans (((aux_same G r p x (p x) t u i ir).mpr eq).trans hu)

theorem chain_injective (hp : Valid G r p) (a : V) (all : ∀ i : Head, Below G r p i.val a) :
    Injective G r p := by
  intro i j eq
  by_cases ne : i = j
  · exact ne
  have nil : ∀ u v : Head, G.tail (p u).val = G.tail (p v).val → v ≠ u →
      Below G r p u.val v.val → False := by
    intro u v same vn b
    have q := strip_below G r v b (fun h => vn (Subtype.ext h))
    rw [← same] at q
    exact no_return G r p hp u q
  exact False.elim ((ancestors_compare G r p (all i) (all j)).elim
    (nil i j eq (Ne.symm ne)) (nil j i eq.symm ne))

end Knuth.Circle
#print axioms Knuth.Circle.from_spine

