import CircleRay
set_option autoImplicit false
namespace Knuth.Circle
open Reference
variable {V E : Type} (G : Digraph V E) (r : V)
local notation "Head" => {y : V // y ≠ r}
local notation "Tree" => ParentMap G r

variable [DecidableEq V] [DecidableEq E]
variable {vs : List V} {n : Nat} (p : ParentMap G r)
local notation "keep" => Used G r
local notation "D" => Prune.D G keep
local notation "up" => Prune.lift G r keep
local notation "small" => ParentMap D r

omit [DecidableEq E] in
theorem all_used (ring : Ring G r p) (several : Several G r p) :
    Prune.retained G r keep p := by
  intro i
  obtain ⟨j,ji,g,en⟩ := several i
  exact ⟨_,(full_tree G r ring j g en).1,i,congrArg Subtype.val
    (replace_away _ _ _ _ _ _ (Ne.symm ji))⟩

omit [DecidableEq E] in
theorem used_live (a : Tree) (v : Valid G r a) : Prune.retained G r keep a :=
  fun i => ⟨a,v,i,rfl⟩

omit [DecidableEq E] in
theorem used_gray (b : small) (gray : GrayFrom D r b) : GrayFrom G r (up b) := by
  obtain ⟨l,nd,cov,adj,hd⟩ := gray
  refine ⟨l.map up,nodup_map_mem _ _ nd (fun _ _ _ _ => Prune.lift_inj G r keep),?_,
    adjacent_map up (fun a b => (Prune.lift_flip G r keep a b).mpr) _ adj,?_⟩
  · intro t
    constructor
    · intro m
      obtain ⟨a,ma,rfl⟩ := List.mem_map.mp m
      exact (Prune.lift_valid G r keep a).mpr ((cov a).mp ma)
    · intro v
      have a := used_live G r t v
      exact List.mem_map.mpr ⟨_,(cov _).mpr (Prune.project_live G r keep t v a),
        Prune.lift_proj G r keep t a⟩
  · rw [List.head?_map,hd]; rfl

variable (ok : Prune.retained G r (Used G r) p)
local notation "P" => Prune.proj G r keep p ok

omit [DecidableEq E] in
theorem used_faithful (b : small) (f : Faithful D r P b) : Faithful G r p (up b) := by
  have lift_joint : ∀ u v, Joint D r P b u v → Joint G r p (up b) u v := by
    intro u v h
    induction h with
    | refl => exact .refl
    | step i eq _ ih =>
      exact .step i (Subtype.ext (congrArg (fun d => d.val.val) eq)) ih
  exact fun i n => lift_joint _ _ (f i (fun eq => n (Subtype.ext (congrArg (fun d => d.val.val) eq))))

omit [DecidableEq E] in
theorem used_binary (few : ¬ ∃ i, Many G r i) : Binary D r P := by
  intro i a b ha hb
  apply Classical.byContradiction
  intro ab
  apply few
  refine ⟨i,?_⟩
  let Arc := {d : E // G.head d = i.val}
  let drop : {d : {d : E // keep d} // (D).head d = i.val} → Arc :=
    fun d => ⟨d.val.val,d.property⟩
  have inj : ∀ u v, drop u = drop v → u = v :=
    fun _ _ eq => Subtype.ext (Subtype.ext (by have h := congrArg Subtype.val eq; exact h))
  have use : ∀ u, ∃ t, Valid G r t ∧ t i = drop u := by
    intro u
    obtain ⟨t,v,ch⟩ := u.val.property
    exact ⟨t,v,Subtype.ext (chosen_identify G r t i ch u.property)⟩
  intro c d
  have spare : ∃ u, drop u ≠ c ∧ drop u ≠ d := by
    by_cases h : drop a ≠ c ∧ drop a ≠ d
    · exact ⟨a,h⟩
    by_cases k : drop b ≠ c ∧ drop b ≠ d
    · exact ⟨b,k⟩
    have ap : drop (P i) ≠ drop a := fun e => ha (inj _ _ e.symm)
    have bp : drop (P i) ≠ drop b := fun e => hb (inj _ _ e.symm)
    have dif : drop a ≠ drop b := fun e => ab (inj _ _ e)
    refine ⟨P i,?_⟩
    by_cases eq : drop a = c
    · have bd : drop b = d := Classical.byContradiction (fun n =>
        k ⟨fun e => dif (eq.trans e.symm),n⟩)
      exact ⟨fun e => ap (e.trans eq.symm),fun e => bp (e.trans bd.symm)⟩
    have ad : drop a = d := Classical.byContradiction (fun n => h ⟨eq,n⟩)
    have bc : drop b = c := Classical.byContradiction (fun n =>
        k ⟨n,fun e => dif (ad.trans e.symm)⟩)
    exact ⟨fun e => bp (e.trans bc.symm),fun e => ap (e.trans ad.symm)⟩
  obtain ⟨u,nu,nv⟩ := spare
  obtain ⟨t,v,e⟩ := use u
  exact ⟨t,v,by rw [e];exact nu,by rw [e];exact nv⟩

theorem binary_case (C : Minor G r vs n) (ring : Ring G r p)
    (several : Several G r p) (few : ¬ ∃ i, Many G r i) : Goal G r p := by
  have hp := all_used G r p ring several
  obtain ⟨a,va⟩ := C.live
  have v : ∃ b, Valid D r b := ⟨_,Prune.project_live G r keep a va (used_live G r a va)⟩
  obtain ⟨b,g,f,_⟩ := endpoint D r vs C.nd C.cov (Prune.proj G r keep p hp)
    (fun i j => ring.inj i j) (used_binary G r p hp few) v r .refl
  exact faithful_goal G r C ring _ (used_gray G r b g) (used_faithful G r p hp b f)

end Knuth.Circle
#print axioms Knuth.Circle.binary_case

