import CircleTools
set_option autoImplicit false
namespace Knuth.Circle
open Reference
variable {V E : Type} (G : Digraph V E) (r : V)
local notation "Head" => {y : V // y ≠ r}
local notation "Tree" => ParentMap G r

variable (s : {y : V // y ≠ r} → Prop)

noncomputable def mix (a b : Tree) : Tree := by
  classical
  exact fun i => if s i then a i else b i

theorem inside (a b : Tree) (i : Head) (h : s i) : mix G r s a b i = a i := by
  classical
  simp [mix,h]

theorem outside (a b : Tree) (i : Head) (h : ¬s i) : mix G r s a b i = b i := by
  classical
  simp [mix,h]

def Closed (j : Head) : Prop :=
  ¬s j ∧ ∀ i : Head, s i → ∀ d : {d : E // G.head d = i.val},
    G.tail d.val = j.val ∨ ∃ k : Head, s k ∧ G.tail d.val = k.val

variable [DecidableEq V]

theorem mix_valid (j : Head) (one : Closed G r s j)
    (a b : Tree) (va : Valid G r a) (vb : Valid G r b) : Valid G r (mix G r s a b) := by
  let w := mix G r s a b
  have before : ∀ y, Avoid G r b j y → Reach G r w y ∧ ∀ i : Head, y = i.val → ¬s i := by
    intro y av
    induction av with
    | root => exact ⟨.root,fun i eq => (i.property eq.symm).elim⟩
    | step i _ z ih =>
      have ni : ¬s i := by
        intro h
        rcases one.2 i h (b i) with e|⟨k,hk,e⟩
        · exact avoid_ne G r b j z e
        exact ih.2 k e hk
      exact ⟨.step i (by rw [show w i = b i from outside G r s a b i ni];exact ih.1),
        fun k eq => (show i=k from Subtype.ext eq) ▸ ni⟩
  have gate : Reach G r w j.val :=
    .step j (by rw [show w j = b j from outside G r s a b j one.1]
                exact (before _ (own_avoid G r b vb j)).1)
  have mid : ∀ y, Reach G r a y → y = j.val ∨ (∃ k : Head, s k ∧ y = k.val) → Reach G r w y := by
    intro y h
    induction h with
    | root => exact fun _ => .root
    | step i _ ih =>
      rintro (e|⟨k,hk,e⟩)
      · rw [e];exact gate
      have ik : i=k := Subtype.ext e
      subst k
      apply Reach.step i
      rw [show w i = a i from inside G r s a b i hk]
      exact ih (one.2 _ hk _)
  apply (valid_iff_reach G r w).mpr
  intro y
  have z := (valid_iff_reach G r b).mp vb y
  induction z with
  | root => exact .root
  | step i _ ih =>
    by_cases h : s i
    · exact mid _ ((valid_iff_reach G r a).mp va _) (Or.inr ⟨i,h,rfl⟩)
    · exact .step i (by rw [show w i = b i from outside G r s a b i h];exact ih)

def Slice (a : Tree) (U : Head → Prop) (A : Tree) (l : List Tree) : Prop :=
  (A::l).Nodup ∧
    (∀ t, t ∈ A::l ↔ Valid G r t ∧ (∀ i, U i → t i = a i)) ∧
    Adjacent (Exchange G r) (A::l)

omit [DecidableEq V] in
def keepFixed (a : Tree) (U : Head → Prop) (d : E) : Prop :=
  ∀ i : Head, G.head d = i.val → U i → d = (a i).val

omit [DecidableEq V] in
theorem keep_iff (a : Tree) (U : Head → Prop) (t : Tree) :
    Prune.retained G r (keepFixed G r a U) t ↔ ∀ i, U i → t i = a i := by
  constructor
  · exact fun h i hi => Subtype.ext (h i i (t i).property hi)
  · intro h i j e u
    have ij : i=j := Subtype.ext ((t i).property.symm.trans e)
    subst j
    exact congrArg Subtype.val (h i u)

theorem slice_at [DecidableEq E] {vs : List V} {n : Nat} (C : Minor G r vs n)
    (a : Tree) (va : Valid G r a) (U : Head → Prop) (y : V) :
    ∃ A l, Slice G r a U A l ∧ ∀ i : Head, Below G r a i.val y → A i = a i := by
  obtain ⟨l,w,sel,nd⟩ := selected_root_path G r a va y
  have ok := (keep_iff G r a U a).mpr (fun _ _ => rfl)
  have incl : ∀ d ∈ l, keepFixed G r a U d := by
    intro d m
    obtain ⟨i,rfl⟩ := sel d m
    exact ok i
  obtain ⟨A,k,f,d,cov,adj⟩ := Prune.restrict_order G r _ (C.kept G r _) l
    ⟨_,w,nd⟩ incl a va ok
  exact ⟨A,k,⟨d,fun t => (cov t).trans (and_congr_right (fun _ => keep_iff G r a U t)),adj⟩,
    fun i h => selected_agrees G r f sel i (on_selected_walk G r a i w sel h)⟩

end Knuth.Circle
#print axioms Knuth.Circle.mix_valid

