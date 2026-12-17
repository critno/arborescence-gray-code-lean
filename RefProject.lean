import RefFuel
set_option autoImplicit false
namespace Knuth.Reference
open Fuse

variable {V E : Type} (G : Digraph V E) (r : V) [DecidableEq V]
local notation "Head" => {y : V // y ≠ r}
local notation "Tree" => ParentMap G r
variable (p : ParentMap G r) (x : {y : V // y ≠ r}) (ok : G.tail (p x).val ≠ x.val)
local notation "N" => Node r x
local notation "ρ" => root r x
local notation "δ" => π G r x (p x) ok
local notation "D'" => D G r x (p x) ok
local notation "small" => ParentMap D' ρ
local notation "tiny" => {y : N // y ≠ ρ}
local notation "P" => project G r x (p x) ok p
local notation "up" => lift G r x (p x) ok

theorem project_injective (inj : Injective G r p) : Injective D' ρ P := by
  intro i j eq
  change δ (G.tail (p (raise r x i)).val) = δ (G.tail (p (raise r x j)).val) at eq
  have both : ∀ v : tiny, G.tail (p (raise r x v)).val ≠ G.tail (p x).val :=
    fun v h => raise_ne r x v (inj _ _ h)
  have back : ∀ u, u ≠ G.tail (p x).val →
      (if (δ u).val = G.tail (p x).val then x.val else (δ u).val) = u := by
    intro u h
    by_cases e : u = x.val
    · subst u
      simp
    · rw [pi_kept _ _ _ _ _ u e]
      simp [h]
  have same := inj (raise r x i) (raise r x j) (by
    rw [← back _ (both i), ← back _ (both j), eq])
  exact Subtype.ext (Subtype.ext (by have z := congrArg Subtype.val same; exact z))

theorem project_binary (two : Binary G r p) : Binary D' ρ P := by
  intro i a b ha hb
  let old : {d : Label G r x // (D').head d = i.val} →
      {d : E // G.head d = (raise r x i).val} :=
    fun d => ⟨d.val.val,congrArg Subtype.val d.property⟩
  have same := two (raise r x i) (old a) (old b)
    (fun e => ha (Subtype.ext (Subtype.ext (by have z := congrArg Subtype.val e; exact z))))
    (fun e => hb (Subtype.ext (Subtype.ext (by have z := congrArg Subtype.val e; exact z))))
  exact Subtype.ext (Subtype.ext (by have z := congrArg Subtype.val same; exact z))

theorem project_budget {xs : List V} (bd : Budget G r p xs) :
    Budget D' ρ P (xs.map δ) := by
  intro i a ha
  let old : {d : E // G.head d = (raise r x i).val} :=
    ⟨a.val.val,congrArg Subtype.val a.property⟩
  have mem := bd (raise r x i) old
    (fun e => ha (Subtype.ext (Subtype.ext (by have z := congrArg Subtype.val e; exact z))))
  exact List.mem_map.mpr ⟨_,mem,pi_kept G r x _ ok i.val.val i.val.property⟩

theorem expand_joint (b : small) {s z : V} (h : Joint G r p (up b) s (δ z).val) :
    Joint G r p (up b) s z := by
  by_cases hz : z = x.val
  · subst z
    rw [pi_x] at h
    exact .step x (lift_x G r x _ ok b) h
  · rw [pi_kept _ _ _ _ _ _ hz] at h
    exact h

theorem lift_joint (b : small) {s z : N} (h : Joint D' ρ P b s z) :
    Joint G r p (up b) s.val z.val := by
  induction h with
  | refl => exact .refl
  | step i e h ih =>
    apply Joint.step (raise r x i)
    · apply Subtype.ext
      rw [lift_old,e]
      rfl
    · exact expand_joint G r p x ok b ih

theorem lift_faithful (b : small) (fb : Faithful D' ρ P b) :
    Faithful G r p (up b) := by
  intro i ne
  have h : i ≠ x := by
    rintro rfl
    exact ne (lift_x _ _ _ _ _ _)
  have smallNe : b (lower r x i h) ≠ P (lower r x i h) := by
    intro e
    apply ne
    apply Subtype.ext
    rw [lift_away _ _ _ _ _ _ _ h,e]
    rfl
  exact expand_joint G r p x ok b (lift_joint G r p x ok b (fb _ smallNe))

theorem lift_below (b : small) {s z : N} (h : Below D' ρ b s z) :
    Below G r (up b) s.val z.val := by
  induction h with
  | refl => exact .refl
  | step i _ ih =>
    apply Below.step (raise r x i)
    rw [lift_old]
    change Below G r (up b) s.val (δ (G.tail (b i).val.val)).val at ih
    by_cases e : G.tail (b i).val.val = x.val
    · rw [e,pi_x] at ih
      rw [e]
      exact .step x (by rw [lift_x]; exact ih)
    · rw [pi_kept _ _ _ _ _ _ e] at ih
      exact ih

theorem project_marked (only : Only G r p) (inj : Injective G r p)
    (rt : G.tail (p x).val = r)
    (b : small) (hb : Valid D' ρ b) (s : V) (mark : Below G r p r s)
    (mb : Marked D' ρ P b (δ s)) : Marked G r p (up b) s := by
  have valid := lift_valid G r x _ ok b hb
  by_cases eset : s = r
  · subst s
    exact suffix_trivial G r valid
  have lowerx : Below G r p x.val s := by
    obtain ⟨i,h,d⟩ := find_first G r p (below_reach G r p mark .root) eset
    have eq := inj i x (h.trans rt.symm)
    subst i
    exact d
  have safeR : ∀ y, Lane G r p s y → y ≠ r := by
    intro y h e
    subst y
    exact eset (lane_legal G r h mark).symm
  by_cases esx : s = x.val
  · subst s
    exact fun y h => (first_fixed G r only inj x rt _ valid (safeR y h)).2
  have safeX : ∀ y, Lane G r p s y → y ≠ x.val := by
    intro y h e
    subst y
    exact esx (lane_legal G r h lowerx).symm
  intro y hy
  have transfer : Lane D' ρ P (δ s) (δ y) := by
    induction hy with
    | start => exact .start
    | add d legal h ih =>
      have hn := safeX _ (.add d legal h)
      rw [pi_kept _ _ _ _ _ _ hn]
      refine Lane.add (G := D') ⟨d,hn⟩ ?_ ih
      intro low
      have l := lift_below G r p x ok P low
      rw [lift_project _ _ _ _ _ _ rfl,pi_kept _ _ _ _ _ s esx] at l
      rw [pi_kept _ _ _ _ _ s esx]
      exact Subtype.ext (legal l)
  have q := lift_below G r p x ok b (mb _ transfer)
  rw [pi_kept _ _ _ _ _ _ (safeX y hy),pi_kept _ _ _ _ _ _ esx] at q
  exact q
end Knuth.Reference

