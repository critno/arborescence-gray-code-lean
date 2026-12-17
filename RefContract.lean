import RefProject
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


theorem lift_gray (fixed : ∀ t : Tree, Valid G r t → t x = p x)
    (b : small) (gb : GrayFrom D' ρ b) : GrayFrom G r (up b) := by
  obtain ⟨l,nd,cov,adj,hd⟩ := gb
  refine ⟨l.map up,nodup_map_mem l up nd (fun _ _ _ _ => lift_inj G r x _ ok),
    ?_,adjacent_map up (lift_exchange G r x _ ok) _ adj,by rw [List.head?_map,hd]; rfl⟩
  intro t
  constructor
  · intro ht
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
    exact lift_valid G r x _ ok a ((cov a).mp ha)
  · intro ht
    exact List.mem_map.mpr ⟨_,(cov _).mpr (project_valid G r x _ ok t ht (fixed t ht)),
      lift_project G r x _ ok t (fixed t ht)⟩

include ok in
theorem solve_project [DecidableEq E] (only : Only G r p) (inj : Injective G r p)
    (rt : G.tail (p x).val = r) (two : Binary G r p)
    (vs xs : List V) (nd : vs.Nodup) (cov : ∀ y, y ∈ vs)
    (bd : Budget G r p xs) (ih : Smaller (vs.length + xs.length)) : Solve G r p := by
  have sz := size_shrinks r x vs nd cov
  have sub : Solve D' ρ P :=
    ih _ _ D' ρ (select (fun y => y ≠ x.val) vs) (xs.map δ) P
      (nodup_select _ _ nd) (fun y => (mem_select _ _ y).mpr (cov _))
      (project_budget G r p x ok bd) (project_injective G r p x ok inj)
      (project_binary G r p x ok two) (by rw [List.length_map]; exact Nat.add_lt_add_right sz _)
  intro live s mark
  obtain ⟨t,ht⟩ := live
  have fixed : ∀ a : Tree, Valid G r a → a x = p x :=
    fun a ha => (first_fixed G r only inj x rt a ha x.property).1
  have mark' := reach_below D' ρ P (project_reach G r x _ ok p rfl
    (below_reach G r p mark .root))
  obtain ⟨b,gb,fb,mb⟩ := sub ⟨_,project_valid G r x _ ok t ht (fixed t ht)⟩ _ mark'
  exact ⟨_,lift_gray G r p x ok fixed b gb,lift_faithful G r p x ok b fb,
    project_marked G r p x ok only inj rt b (gray_valid D' ρ gb) s mark mb⟩

theorem solve_only [DecidableEq E] (only : Only G r p) (inj : Injective G r p)
    (two : Binary G r p) (vs xs : List V) (nd : vs.Nodup) (cov : ∀ y, y ∈ vs)
    (bd : Budget G r p xs) (ih : Smaller (vs.length + xs.length)) : Solve G r p := by
  by_cases single : ∀ y, y = r
  · exact vertex_only G r p single
  intro live
  obtain ⟨t,ht⟩ := live
  obtain ⟨y,ne⟩ := Classical.not_forall.mp single
  obtain ⟨i,e,_⟩ := find_first G r t ((valid_iff_reach G r t).mp ht _) ne
  have rt := only i _ e
  rw [rt] at e
  exact solve_project G r p i (by rw [e]; exact Ne.symm i.property) only inj e two vs xs nd cov bd ih ⟨t,ht⟩
end Knuth.Reference
#print axioms Knuth.Reference.solve_only

