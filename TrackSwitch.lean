import Knuth
set_option autoImplicit false
namespace Knuth
universe u
theorem switch_middle {A : Type u} {R : A → A → Prop}
    (symm : ∀ a b, R a b → R b a)
    (l m t : List A) (lm : m ≠ []) (ll : l ≠ []) (lt : t ≠ [])
    (h₁ : Adjacent R l) (h₂ : Adjacent R m) (h₃ : Adjacent R t)
    (join₁ : ∀ a b, l.getLast? = some a → m.getLast? = some b → R a b)
    (join₂ : ∀ a b, m.head? = some a → t.head? = some b → R a b) :
    Adjacent R ((l ++ m.reverse) ++ t) ∧
      ((l ++ m.reverse) ++ t).Perm ((l ++ m) ++ t) ∧
      ((l ++ m.reverse) ++ t).head? = l.head? ∧
      ((l ++ m.reverse) ++ t).getLast? = t.getLast? := by
  have last_t : ∃ x, t.getLast? = some x := by
    cases h : t.getLast? with
    | none => exact False.elim (lt (List.getLast?_eq_none_iff.mp h))
    | some x => exact ⟨x, rfl⟩
  have first_l : ∃ x, l.head? = some x := by
    cases l with
    | nil => exact False.elim (ll rfl)
    | cons a l => exact ⟨a, rfl⟩
  have last_m : ∃ x, m.head? = some x := by
    cases m with
    | nil => exact False.elim (lm rfl)
    | cons a m => exact ⟨a, rfl⟩
  obtain ⟨a, ha⟩ := first_l
  obtain ⟨b, hb⟩ := last_t
  obtain ⟨c, hc⟩ := last_m
  refine ⟨?_, ((List.reverse_perm m).append_left l).append_right t, ?_, ?_⟩
  · refine adjacent_append _ _ ?_ h₃ ?_
    · apply adjacent_append _ _ h₁ (adjacent_reverse symm m h₂)
      intro i j hi hj
      exact join₁ i j hi (by simpa only [List.head?_reverse] using hj)
    · intro i j hi hj
      apply join₂ i j _ hj
      simpa [List.getLast?_append, List.getLast?_reverse, hc] using hi
  · simp [List.head?_append, ha]
  · simp [List.getLast?_append, hb]
#print axioms switch_middle
end Knuth
