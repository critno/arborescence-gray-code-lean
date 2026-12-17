import RefCycles

set_option autoImplicit false
namespace Knuth.Reference

variable {V E : Type} (G : Digraph V E) (r : V)
local notation "Head" => {y : V // y ≠ r}
local notation "Tree" => ParentMap G r

def Budget (p : Tree) (xs : List V) : Prop :=
  ∀ i : Head, ∀ d : {e : E // G.head e = i.val}, d ≠ p i → i.val ∈ xs

def Only (p : Tree) : Prop :=
  ∀ i : Head, ∀ d : {e : E // G.head e = i.val}, G.tail d.val = r → d = p i

variable [DecidableEq V]

def Solve (p : Tree) : Prop :=
  (∃ t, Valid G r t) → ∀ s, Below G r p r s →
    ∃ t, GrayFrom G r t ∧ Faithful G r p t ∧ Marked G r p t s

def Smaller (fuel : Nat) : Prop :=
  ∀ (V E : Type) [DecidableEq V] [DecidableEq E] (G : Digraph V E) (r : V)
    (vs xs : List V) (p : ParentMap G r), vs.Nodup → (∀ y, y ∈ vs) →
    Budget G r p xs → Injective G r p → Binary G r p →
    vs.length + xs.length < fuel → Solve G r p

theorem vertex_only (p : Tree) (one : ∀ y, y = r) : Solve G r p := by
  intro live s _
  have emp : ∀ i : Head, False := fun i => i.property (one _)
  have eq : ∀ a b : Tree, a = b := fun a b => funext fun i => False.elim (emp i)
  obtain ⟨t,ht⟩ := live
  refine ⟨t,⟨[t],by simp,?_,by simp [Adjacent],rfl⟩,fun i => False.elim (emp i),?_⟩
  · intro a
    rw [eq a t]
    exact iff_of_true List.mem_cons_self ht
  · rw [one s]
    exact suffix_trivial G r ht

omit [DecidableEq V] in
theorem find_first (a : Tree) {y : V} (path : Reach G r a y) (ny : y ≠ r) :
    ∃ x : Head, G.tail (a x).val = r ∧ Below G r a x.val y := by
  classical
  induction path with
  | root => exact False.elim (ny rfl)
  | step x d ih =>
    by_cases h : G.tail (a x).val = r
    · exact ⟨x,h,.refl⟩
    · obtain ⟨i,hi,k⟩ := ih h
      exact ⟨i,hi,.step x k⟩

theorem first_fixed {p : Tree} (only : Only G r p) (inj : Injective G r p)
    (x : Head) (rt : G.tail (p x).val = r) (a : Tree) (ha : Valid G r a)
    {y : V} (ny : y ≠ r) : a x = p x ∧ Below G r a x.val y := by
  obtain ⟨i,hi,d⟩ := find_first G r a ((valid_iff_reach G r a).mp ha y) ny
  have eq := only i _ hi
  rw [eq] at hi
  have same := inj i x (hi.trans rt.symm)
  subst i
  exact ⟨eq,d⟩

end Knuth.Reference

