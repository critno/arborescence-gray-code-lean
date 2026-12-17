import NonInitial
import TwoOutside
set_option autoImplicit false
namespace Knuth
variable {V E : Type} (G : Digraph V E) (r : V) [DecidableEq V] [DecidableEq E]
local notation "Tree" => ParentMap G r
local notation "Head" => {y : V // y ≠ r}


def IsSpanning (p : List E) : Prop := ∀ i : Head, i.val ∈ p.map G.head

variable {vs : List V} {n : Nat} {p : List E} {x : {y : V // y ≠ r}}
variable {e f : {d : E // G.head d = x.val}} {Q : List (ParentMap G r)} {Y q : ParentMap G r}
namespace FailureSplit
variable (B : FailureSplit G r vs n p x e f Q Y q)
include B


/-- Establish the first-run condition from scratch, by the switch in the
    run containing X. In particular the condition need no longer be a
    hypothesis of the non-spanning three-row reduction. -/
theorem seam_in_first_run (S : List Tree) (run : FirstRun G r x f Q S)
    (X : Tree) (s : Seam G r x e f X) : X ∈ S := by
  classical
  have xm := B.contains G r X s.1 s.2.1
  rcases run.rest with eq | ⟨D,a,eq,h,ne⟩
  · exact eq.symm ▸ xm
  subst Q
  apply Classical.byContradiction
  intro nS
  have sm := (List.mem_append.mp xm).resolve_left nS
  have sf : rowFlag G r x f a = false := by
    cases ha : rowFlag G r x f a
    · rfl
    exact False.elim (ne ((rowFlag_iff G r x f a).mp ha))
  have yr := (rowFlag_iff G r x f Y).mpr B.first
  obtain ⟨walk,w,m⟩ := B.row_trip G r q X (B.valid_last G r) s.1 B.last s.2.1
  obtain ⟨b,sp⟩ := Twins.noninitial_splice (Exchange G r) (fun _ _ => exchange_symm G r)
    (rowFlag G r x f) S D Y X a q B.start yr h sf B.finish B.order.2.2 B.order.1 sm walk w m
  cases b
  · exact B.no_splice G r Y X B.path s sp
  · exact B.no_splice_rev G r Y X B.path s sp

theorem spanning_or_three :
    IsSpanning G r p ∨
      ∃ X a b, Q = [Y,X,q] ∧ ThreeRows G r vs n p x e f Y X q ∧ TwoOutside G r p Y X q a b := by
  classical
  by_cases h : ∃ i : Head, i.val ∉ p.map G.head
  · right
    obtain ⟨i,hi⟩ := h
    obtain ⟨S,run⟩ := first_run_exists G r x f Q
    obtain ⟨X,eq,T⟩ := B.nonspanning_three G r S run (B.seam_in_first_run G r S run) i hi
    obtain ⟨a,b,A⟩ := T.two_outside G r
    exact ⟨X,a,b,eq,T,A⟩
  · exact Or.inl (fun i => Classical.byContradiction (fun n => h ⟨i,n⟩))

end FailureSplit

/-- The two remaining genuine cases. No restriction on the inputs to
    GeneralKnuth, no user-provided ordering, track choice or seam witness. -/
theorem induction_spanning_or_three
    (span : ∀ (U F : Type) [DecidableEq U] [DecidableEq F] (D : Digraph U F) (s : U)
      (vs : List U) (n : Nat) (p : List F) (x : {y : U // y ≠ s})
      (e f : {d : F // D.head d = x.val}) (Q : List (ParentMap D s)) (Y q : ParentMap D s),
      FailureSplit D s vs n p x e f Q Y q → IsSpanning D s p → False)
    (fork : ∀ (U F : Type) [DecidableEq U] [DecidableEq F] (D : Digraph U F) (s : U)
      (vs : List U) (n : Nat) (p : List F) (x : {y : U // y ≠ s})
      (e f : {d : F // D.head d = x.val}) (Y X q : ParentMap D s) (a b : {y : U // y ≠ s}),
      ThreeRows D s vs n p x e f Y X q → TwoOutside D s p Y X q a b → False) :
    GeneralKnuth := by
  apply induction_failure
  intro U F _ _ D s vs n p C
  obtain ⟨x,e,he,extra⟩ := failure_has_root D s C
  obtain ⟨f,Q,Y,q,B⟩ := split_at_root D s C (x := x) (e := e) he extra
  rcases B.spanning_or_three D s with h | ⟨X,a,b,_,T,A⟩
  · exact span U F D s vs n p x e f Q Y q B h
  · exact fork U F D s vs n p x e f Y X q a b T A

end Knuth
#print axioms Knuth.FailureSplit.seam_in_first_run
#print axioms Knuth.FailureSplit.spanning_or_three
#print axioms Knuth.induction_spanning_or_three

