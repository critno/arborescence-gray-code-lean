import RefAux
import RefRotate
set_option autoImplicit false
namespace Knuth.Reference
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


theorem before_bridge (b : small) (hb : Valid H x.val b) :
    ¬ Below H x.val b r z₀ := by
  intro d
  apply no_return H x.val b hb ι
  rw [aux_bridge G r p x b]
  exact d

theorem bridge_tail (b : small) {a : V} (na : a ≠ r) (d : Below H x.val b a r) :
    Below H x.val b a z₀ := by
  have h := strip_below H x.val ι d (Ne.symm na)
  rw [aux_bridge G r p x b] at h
  exact h

theorem old_avoid (b : small) {a : V} (d : Below H x.val b r a) :
    Avoid G r (up b) x a := by
  induction d with
  | refl => exact .root
  | step i d ih =>
    by_cases ir : i.val = r
    · rw [ir]; exact .root
    · rw [aux_aux_tail G r p x e b i ir] at ih
      exact .step ⟨i.val,ir⟩ (fun h => i.property (congrArg Subtype.val h)) ih

theorem old_below (b : small) {a y : V} (d : Below H x.val b a y)
    (nr : ¬ Below H x.val b a r) : Below G r (up b) a y := by
  induction d with
  | refl => exact .refl
  | step i d ih =>
    have ir : i.val ≠ r := by
      intro eq
      apply nr
      have st : Below H x.val b a i.val := .step i d
      rw [eq] at st
      exact st
    rw [aux_aux_tail G r p x e b i ir] at ih
    exact .step ⟨i.val,ir⟩ ih

theorem old_before (b : small) (hb : Valid H x.val b) {a y : V} (d : Below H x.val b a y)
    (before : Below H x.val b y z₀) : Below G r (up b) a y := by
  induction d with
  | refl => exact .refl
  | step i d ih =>
    have ir : i.val ≠ r := fun eq => before_bridge G r p x b hb (by rw [eq] at before; exact before)
    have step : Below H x.val b ((H).tail (b i).val) i.val := .step i .refl
    have h := ih (below_trans H x.val b step before)
    rw [aux_aux_tail G r p x e b i ir] at h
    exact .step ⟨i.val,ir⟩ h

theorem old_joint (b : small) (t : Tree) {a y : V} (d : Joint H x.val P b a y)
    (nr : ¬ Joint H x.val P b a r)
    (same : ∀ i : Head, Joint H x.val P b a i.val → t i = up b i) :
    Joint G r p t a y := by
  induction d with
  | refl => exact .refl
  | step i eq d ih =>
    have step : Joint H x.val P b a i.val := .step i eq d
    have ir : i.val ≠ r := fun h => nr (by rw [h] at step; exact step)
    rw [aux_tail G r p x p i ir] at ih
    exact .step ⟨i.val,ir⟩ ((same _ step).trans ((aux_match G r p x e b i ir).mp eq)) ih

theorem old_joint_before (b : small) (hb : Valid H x.val b)
    {a y : V} (d : Joint H x.val P b a y) (before : Below H x.val b y z₀) :
    Joint G r p (up b) a y := by
  induction d with
  | refl => exact .refl
  | step i eq d ih =>
    have ir : i.val ≠ r := fun h => before_bridge G r p x b hb (by rw [h] at before; exact before)
    have step : Below H x.val b ((H).tail (P i).val) i.val := .step i (by rw [eq]; exact .refl)
    have h := ih (below_trans H x.val b step before)
    rw [aux_tail G r p x p i ir] at h
    exact .step ⟨i.val,ir⟩ ((aux_match G r p x e b i ir).mp eq) h

theorem prefix_joint (b : small) (d : Joint H x.val P b x.val r) :
    Joint H x.val P b x.val z₀ := by
  have h := (joint_strip H x.val ι d (Ne.symm x.property)).2
  rw [aux_bridge G r p x P] at h
  exact h

theorem split_joint {t : Tree} {a y : V} (d : Joint G r p t r y) (seg : Below G r p a y) :
    Joint G r p t r a ∧ Joint G r p t a y := by
  induction d with
  | refl =>
    have eq := end_root G r p seg
    subst a
    exact ⟨.refl,.refl⟩
  | step i e path ih =>
    by_cases h : i.val = a
    · subst a
      exact ⟨.step i e path,.refl⟩
    · have chopped := ih (strip_below G r i seg h)
      exact ⟨chopped.1,.step i e chopped.2⟩

/-- All holes except the pivot have certificates disjoint from the
    pivot and from the artificial bridge. -/
theorem unchanged_gap (b : small) (fb : Faithful H x.val P b) (j : Head)
    (jr : Joint H x.val P b j.val r)
    (unique : ∀ i : tiny, b i ≠ P i → Joint H x.val P b i.val r → i.val = j.val)
    (t : Tree) (same : ∀ i, i ≠ x → i ≠ j → t i = up b i)
    (i : Head) (ne : t i ≠ p i) (ix : i ≠ x) (ij : i ≠ j) :
    Joint G r p t i.val (G.tail (p i).val) := by
  let k : tiny := ⟨i.val,fun eq => ix (Subtype.ext eq)⟩
  have nk : b k ≠ P k :=
    fun eq => ne ((same i ix ij).trans ((aux_match G r p x e b k i.property).mp eq))
  have nr : ¬ Joint H x.val P b i.val r := fun h => ij (Subtype.ext (unique k nk h))
  have path := fb k nk
  rw [aux_tail G r p x p k i.property] at path
  apply old_joint G r p x e b t path nr
  intro u h
  have uo : u ≠ x := by
    intro q
    subst u
    exact ix (Subtype.ext (end_root H x.val P (joint_left H x.val h)))
  have uj : u ≠ j := by
    rintro rfl
    exact nr (joint_trans H x.val h jr)
  exact same u uo uj

theorem no_gaps (b : small) (d : Joint H x.val P b x.val r) (i : tiny)
    (ne : b i ≠ P i) (h : Joint H x.val P b i.val r) : False := by
  have hi := (split_joint H x.val P d (joint_left H x.val h)).1
  exact ne (joint_strip H x.val i hi i.property).1

end Knuth.Reference
#print axioms Knuth.Reference.unchanged_gap

