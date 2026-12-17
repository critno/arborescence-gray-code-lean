import CircleUnique
import CircleInduction

set_option autoImplicit false
namespace Knuth

theorem Circle.single_entry : Circle.SingleEntryLaw := by
  intro V E dv de G r vs n p C ring few
  exact Circle.unique_case G r p C ring few

theorem Circle.parity : Circle.ParityLaw := Circle.parity_of_single Circle.single_entry

/-- Path-prescribed Gray enumeration of all labelled rooted
    out-arborescences on arbitrary finite digraphs, including parallel arcs. -/
theorem general : GeneralKnuth := general_of_single Circle.single_entry

theorem path_prescribed {nv ne : Nat} (G : Digraph (Fin nv) (Fin ne)) (r : Fin nv)
    (path : List (Fin ne)) (hp : RootPath G r path)
    (live : ∃ a, Valid G r a ∧ Extends G r a path) :
    ∃ L, L.Nodup ∧ (∀ a, a ∈ L ↔ Valid G r a) ∧ Adjacent (Exchange G r) L ∧
      ∃ a rest, L = a :: rest ∧ Extends G r a path :=
  general nv ne G r path hp live

end Knuth
#print axioms Knuth.Circle.single_entry
#print axioms Knuth.Circle.parity
#print axioms Knuth.general
#print axioms Knuth.path_prescribed

