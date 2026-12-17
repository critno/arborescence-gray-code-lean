import CircleBinary
import CircleReduce
import HeavyClosure

set_option autoImplicit false
namespace Knuth.Circle
open Reference

/-- This isolates precisely the one-entry circle subcase. -/
def SingleEntryLaw : Prop :=
  ∀ (V E : Type) [DecidableEq V] [DecidableEq E] (G : Digraph V E) (r : V)
    (vs : List V) (n : Nat) (p : ParentMap G r), Minor G r vs n → Ring G r p →
      ¬ Several G r p → Goal G r p

theorem by_size (one : SingleEntryLaw) (fuel : Nat) : Before fuel := by
  induction fuel using Nat.strongRecOn with
  | ind bound ih =>
    intro V E dv de G r vs n p C ring lt
    have sub := ih (vs.length+n) lt
    by_cases several : Several G r p
    case neg => exact one _ _ G r vs n p C ring several
    by_cases many : ∃ i, Many G r i
    case neg => exact binary_case G r p C ring several many
    obtain ⟨h,rich⟩ := many
    by_cases only : Only G r p
    · obtain ⟨y,off⟩ := ring.some
      have ny : y ≠ r := by intro eq;subst y;exact off .refl
      obtain ⟨a,v⟩ := C.live
      obtain ⟨x,rt,_⟩ := find_first G r a ((valid_iff_reach G r a).mp v y) ny
      rw [only x _ rt] at rt
      exact solve_lower G r p x (by rw [rt];exact Ne.symm x.property) C ring only rt sub
    obtain ⟨x,bad⟩ := Classical.not_forall.mp only
    obtain ⟨e,bad⟩ := Classical.not_forall.mp bad
    have rt := Classical.byContradiction (show ¬¬ G.tail e.val = r from
      fun nt => bad (fun z => False.elim (nt z)))
    have ne : e ≠ p x := fun eq => bad (fun _ => eq)
    by_cases on : Below G r p r x.val
    · exact many_case G r p x e C ring on ne rt h rich several
    · exact enter_cycle G r p x e C ring rt on sub

theorem parity_of_single (one : SingleEntryLaw) : ParityLaw := by
  intro V E dv de G r vs n p C ring
  exact by_size one (vs.length+n+1) V E G r vs n p C ring (Nat.lt_succ_self _)

end Knuth.Circle

namespace Knuth

theorem general_of_single (one : Circle.SingleEntryLaw) : GeneralKnuth := by
  apply induction_spanning
  intro U F du df D s vs n p x e f Q Y q B sp
  by_cases h : Heavy D s Y x
  · exact B.heavy D s sp h
  · exact B.light_from D s (Circle.parity_of_single one) sp h

end Knuth
#print axioms Knuth.general_of_single

