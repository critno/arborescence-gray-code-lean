import RefShell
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


theorem aux_tail (a : Tree) (i : tiny) (hr : i.val ≠ r) :
    (H).tail (toAux G r x.val z₀ a i).val = G.tail (a ⟨i.val,hr⟩).val := by
  simp [toAux,hr,auxGraph]

theorem aux_aux_tail (b : small) (i : tiny) (hr : i.val ≠ r) :
    (H).tail (b i).val = G.tail (up b ⟨i.val,hr⟩).val := by
  have h := aux_tail G r p x (up b) i hr
  rw [to_from_aux] at h
  exact h

theorem aux_bridge (b : small) : (H).tail (b ι).val = z₀ := by
  rw [aux_root_forced G r _ _ _ b]
  rfl

theorem aux_same (b c : small) (i : tiny) (hr : i.val ≠ r) :
    b i = c i ↔ up b ⟨i.val,hr⟩ = up c ⟨i.val,hr⟩ := by
  have eq := aux_choice_eq_iff G r x.val z₀ (up b) (up c) i hr
  rw [to_from_aux,to_from_aux] at eq
  exact ⟨fun h => Subtype.ext (eq.mp (congrArg Subtype.val h)),
    fun h => Subtype.ext (eq.mpr (congrArg Subtype.val h))⟩

theorem aux_match (b : small) (i : tiny) (hr : i.val ≠ r) :
    b i = P i ↔ up b ⟨i.val,hr⟩ = p ⟨i.val,hr⟩ := by
  have eq := aux_choice_eq_iff G r x.val z₀ (up b) p i hr
  rw [to_from_aux] at eq
  exact ⟨fun h => Subtype.ext (eq.mp (congrArg Subtype.val h)),
    fun h => Subtype.ext (eq.mpr (congrArg Subtype.val h))⟩

theorem aux_gap_old (b : small) (i : tiny) (n : b i ≠ P i) : i.val ≠ r := by
  intro eq
  have same : i = ι := Subtype.ext eq
  subst i
  apply n
  exact Subtype.ext ((aux_root_forced G r _ _ _ b).trans (aux_root_forced G r _ _ _ P).symm)

theorem aux_inj (inj : Injective G r p) : Injective H x.val P := by
  intro i j h
  by_cases ir : i.val = r
  · by_cases jr : j.val = r
    · exact Subtype.ext (ir.trans jr.symm)
    · have ie : i = ι := Subtype.ext ir
      subst i
      rw [aux_bridge G r p x P,aux_tail G r p x p j jr] at h
      have same := inj x ⟨j.val,jr⟩ h
      exact False.elim (j.property (congrArg Subtype.val same.symm))
  · by_cases jr : j.val = r
    · have je : j = ι := Subtype.ext jr
      subst j
      rw [aux_bridge G r p x P,aux_tail G r p x p i ir] at h
      have same := inj ⟨i.val,ir⟩ x h
      exact False.elim (i.property (congrArg Subtype.val same))
    · rw [aux_tail G r p x p i ir,aux_tail G r p x p j jr] at h
      have eq := inj ⟨i.val,ir⟩ ⟨j.val,jr⟩ h
      have q := congrArg Subtype.val eq
      exact Subtype.ext q

theorem aux_two (two : Binary G r p) : Binary H x.val P := by
  intro i a b ha hb
  let t := replace H x.val P i a
  let u := replace H x.val P i b
  have ht : t i = a := replace_at _ _ _ _ _
  have hu : u i = b := replace_at _ _ _ _ _
  have na : t i ≠ P i := fun eq => ha (ht.symm.trans eq)
  have nb : u i ≠ P i := fun eq => hb (hu.symm.trans eq)
  have ir := aux_gap_old G r p x t i na
  have eq := two ⟨i.val,ir⟩ _ _
    (mt (aux_match G r p x (p x) t i ir).mpr na)
    (mt (aux_match G r p x (p x) u i ir).mpr nb)
  exact ht.symm.trans (((aux_same G r p x (p x) t u i ir).mpr eq).trans hu)

theorem aux_budget {xs : List V} (bd : Budget G r p xs) : Budget H x.val P (xs.erase x.val) := by
  intro i a ha
  let t := replace H x.val P i a
  have ht : t i = a := replace_at _ _ _ _ _
  have na : t i ≠ P i := fun eq => ha (ht.symm.trans eq)
  have ir := aux_gap_old G r p x t i na
  exact (List.mem_erase_of_ne i.property).mpr (bd ⟨i.val,ir⟩ _
    (mt (aux_match G r p x (p x) t i ir).mpr na))

theorem aux_solver [DecidableEq E] (ne : e ≠ p x) (inj : Injective G r p)
    (two : Binary G r p) (vs xs : List V) (nd : vs.Nodup) (cov : ∀ y, y ∈ vs)
    (bd : Budget G r p xs) (ih : Smaller (vs.length + xs.length)) : Solve H x.val P := by
  have mem := bd x e ne
  have mpos := List.length_pos_of_mem mem
  exact ih _ _ H x.val vs (xs.erase x.val) P nd cov
    (aux_budget G r p x bd) (aux_inj G r p x inj) (aux_two G r p x two)
    (by rw [List.length_erase_of_mem mem]; omega)
end Knuth.Reference
#print axioms Knuth.Reference.aux_solver

