import CircleTools
set_option autoImplicit false
namespace Knuth.Circle
open Reference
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


theorem lower_path {s y : V} (d : Below G r p s y) : Below D' ρ P (δ s) (δ y) := by
  induction d with
  | refl => exact .refl
  | step i d ih =>
    by_cases ix : i = x
    · subst i
      rw [pi_x,← pi_kept G r x (p x) ok _ ok]
      exact ih
    · rw [pi_kept G r x _ ok _ (show i.val ≠ x.val from fun e => ix (Subtype.ext e))]
      exact .step (lower r x i ix) ih

theorem lower_path_iff (y : N) :
    Below D' ρ P ρ y ↔ Below G r p r y.val := by
  constructor
  · intro h
    have q := lift_below G r p x ok P h
    rw [lift_project _ _ _ _ _ _ rfl] at q
    exact q
  · intro h
    have q := lower_path G r p x ok h
    rw [pi_root,pi_kept _ _ _ _ _ y.val y.property] at q
    exact q

theorem lower_ring (rt : G.tail (p x).val = r) (ring : Ring G r p) : Ring D' ρ P := by
  refine ⟨project_injective G r p x ok ring.inj,?_,?_,?_⟩
  · obtain ⟨y,h⟩ := ring.some
    have ny : y ≠ x.val := by
      intro e; subst y; apply h; exact .step x (by rw [rt]; exact .refl)
    exact ⟨⟨y,ny⟩,fun q => h ((lower_path_iff G r p x ok _).mp q)⟩
  · intro y z hy hz
    have d := ring.all y.val z.val
      (mt (lower_path_iff G r p x ok y).mpr hy)
      (mt (lower_path_iff G r p x ok z).mpr hz)
    have q := lower_path G r p x ok d
    rw [pi_kept _ _ _ _ _ y.val y.property,pi_kept _ _ _ _ _ z.val z.property] at q
    exact q
  · intro i h a b ha hb
    let old : {d : Label G r x // (D').head d = i.val} →
        {d : E // G.head d = (raise r x i).val} :=
      fun d => ⟨d.val.val,congrArg Subtype.val d.property⟩
    have same := ring.path (raise r x i) ((lower_path_iff G r p x ok i.val).mp h) (old a) (old b)
      (fun e => ha (Subtype.ext (Subtype.ext (by have z := congrArg Subtype.val e; exact z))))
      (fun e => hb (Subtype.ext (Subtype.ext (by have z := congrArg Subtype.val e; exact z))))
    exact Subtype.ext (Subtype.ext (by have z := congrArg Subtype.val same; exact z))

theorem expanded_iff (y : V) (rt : G.tail (p x).val = r) :
    Below D' ρ P ρ (δ y) ↔ Below G r p r y := by
  by_cases hy : y = x.val
  · subst y
    rw [pi_x]
    exact iff_of_true (by rw [show (⟨G.tail (p x).val,ok⟩ : N) = ρ from Subtype.ext rt]; exact .refl)
      (.step x (by rw [rt];exact .refl))
  · rw [pi_kept _ _ _ _ _ _ hy]
    exact lower_path_iff G r p x ok _

theorem expand_gap (rt : G.tail (p x).val = r) (b : small) (g : Gap D' ρ P b) :
    Gap G r p (up b) := by
  obtain ⟨i,hi,all⟩ := g
  refine ⟨raise r x i,⟨mt (lower_path_iff G r p x ok i.val).mpr hi.1,?_⟩,?_⟩
  · rw [lift_old]
    exact (expanded_iff G r p x ok (G.tail (b i).val.val) rt).mp hi.2
  · intro j nj ji
    by_cases jx : j=x
    · subst j; exact lift_x _ _ _ _ _ _
    have eq := all (lower r x j jx) (mt (lower_path_iff G r p x ok _).mp nj)
      (fun e => ji (congrArg (raise r x) e))
    apply Subtype.ext
    rw [lift_away _ _ _ _ _ _ _ jx,eq]
    rfl

variable [DecidableEq E]

theorem expand_odd (b : small) (odd : Odd D' ρ P b) : Odd G r p (up b) := by
  obtain ⟨xs,nd,cov,k,h⟩ := odd
  refine ⟨x :: xs.map (raise r x),?_,?_,k,?_⟩
  · apply List.nodup_cons.mpr
    refine ⟨?_,nodup_map_mem _ _ nd ?_⟩
    · intro m
      obtain ⟨i,_,e⟩ := List.mem_map.mp m
      exact raise_ne _ _ i e
    · intro i _ j _ eq
      have val := congrArg Subtype.val eq
      exact Subtype.ext (Subtype.ext val)
  · intro i
    by_cases ix : i=x
    · exact List.mem_cons.mpr (Or.inl ix)
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨lower r x i ix,cov _,rfl⟩)
  · have root : diffMark G r p (up b) x = false := by simp [diffMark]
    simp only [List.countP_cons,root,Bool.false_eq_true,if_false,Nat.add_zero,List.countP_map]
    rw [← h]
    apply List.countP_congr
    intro i _
    have same : p (raise r x i) = up b (raise r x i) ↔ P i = b i := by
      constructor
      · intro eq
        have v := congrArg Subtype.val eq
        rw [lift_old] at v
        exact Subtype.ext (Subtype.ext v)
      · intro eq
        apply Subtype.ext
        rw [lift_old,← eq]
        rfl
    simp only [diffMark,Function.comp_apply,ne_eq,same]

include ok in
theorem solve_lower {vs : List V} {n : Nat} (C : Minor G r vs n)
    (ring : Ring G r p) (only : Only G r p) (rt : G.tail (p x).val = r)
    (ih : Before (vs.length+n)) : Goal G r p := by
  have fixed : ∀ t : Tree, Valid G r t → t x = p x :=
    fun t h => (first_fixed G r only ring.inj x rt t h x.property).1
  have size := size_shrinks r x vs C.nd C.cov
  let ws := select (fun y => y ≠ x.val) vs
  have bound := tree_bound_lift G r D' ρ C.bd up
    (fun _ _ _ _ => lift_inj G r x _ ok) (lift_valid G r x _ ok)
  have prev : SmallerA (ws.length+n+1) := by
    intro U F u v D s ys m nd cov bd h
    exact C.ih _ _ D s ys m nd cov bd (by unfold ws at h; omega)
  obtain ⟨a,ha⟩ := C.live
  have lower : Minor D' ρ ws n :=
    ⟨nodup_select _ _ C.nd,fun y => (mem_select _ _ y).mpr (C.cov _),bound,prev,
      _, project_valid G r x _ ok a ha (fixed a ha)⟩
  obtain ⟨b,gb,gap,odd⟩ := ih _ _ _ _ _ _ _ lower (lower_ring G r p x ok rt ring)
    (Nat.add_lt_add_right size _)
  exact ⟨_,lift_gray G r p x ok fixed b gb,expand_gap G r p x ok rt b gap,
    expand_odd G r p x ok b odd⟩
end Knuth.Circle
#print axioms Knuth.Circle.solve_lower

