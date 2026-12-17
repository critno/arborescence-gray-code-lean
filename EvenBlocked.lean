import ThreeElimination
import EvenRows
set_option autoImplicit false
namespace Knuth
variable {V E : Type} (G : Digraph V E) (r : V) [DecidableEq V] [DecidableEq E]
local notation "Tree" => ParentMap G r
local notation "Head" => {y : V // y ≠ r}


variable {vs : List V} {n : Nat} {p : List E} {x : {y : V // y ≠ r}}
variable {e f : {d : E // G.head d = x.val}} {Q : List (ParentMap G r)} {Y q : ParentMap G r}
namespace FailureSplit
variable (B : FailureSplit G r vs n p x e f Q Y q)
include B

/-- Every even simple route in the actual fixed-parent fibre suffices,
    with no run or segment hypotheses. -/
theorem no_even (X : Tree) (s : Seam G r x e f X)
    (l : List Tree) (trip : Frontier.Trip (Exchange G r) Y X l)
    (nd : l.Nodup) (m : ∀ t ∈ l, Valid G r t ∧ t x = f)
    (even : ∃ k, l.length = k+k+1) : False := by
  classical
  obtain ⟨S,run⟩ := first_run_exists G r x f Q
  have sx := B.seam_in_first_run G r S run X s
  have ext : ∃ D, Q = S ++ D ∧
      (D = [] ∨ ∃ a, D.head? = some a ∧ rowFlag G r x f a = false) := by
    rcases run.rest with eq | ⟨D,a,eq,h,ne⟩
    · exact ⟨[],by rw [List.append_nil,eq],Or.inl rfl⟩
    refine ⟨D,eq,Or.inr ⟨a,h,?_⟩⟩
    cases ha : rowFlag G r x f a
    · rfl
    exact False.elim (ne ((rowFlag_iff G r x f a).mp ha))
  obtain ⟨D,eq,first⟩ := ext
  subst Q
  have sh : S.head? = some Y := by
    cases S with
    | nil => contradiction
    | cons a _ => exact B.start
  obtain ⟨walk,w,wm⟩ := B.row_trip G r q Y (B.valid_last G r) (B.valid_first G r) B.last B.first
  have sp := Twins.even_row_splice (Exchange G r) (fun _ _ => exchange_symm G r) (rowFlag G r x f)
    S D Y X q sh sx (fun t h => (rowFlag_iff G r x f _).mpr (run.rows t h))
    first B.finish B.order.2.2 B.order.1 l trip nd
    (fun t h => ⟨B.contains G r t (m t h).1 (m t h).2,(rowFlag_iff G r x f _).mpr (m t h).2⟩)
    even walk w wm
  exact B.no_splice_rev G r Y X B.path s sp

theorem no_even_diff (X : Tree) (s : Seam G r x e f X)
    (coords : List Head) (nd : coords.Nodup) (cov : ∀ i, i ∈ coords)
    (even : ∃ k, coords.countP (diffMark G r Y X) = k+k) : False := by
  obtain ⟨l,hd,tl,adj,ln,len,m⟩ := simple_hamming_path G r coords nd cov Y X
    (B.valid_first G r) s.1
  obtain ⟨k,h⟩ := even
  refine B.no_even G r X s l ⟨hd,tl,adj⟩ ln ?_ ⟨k,by rw [len,h]⟩
  intro t ht
  obtain ⟨v,a⟩ := m t ht
  exact ⟨v,(a x).elim (fun e => e.trans B.first) (fun e => e.trans s.2.1)⟩

end FailureSplit
end Knuth
#print axioms Knuth.FailureSplit.no_even
#print axioms Knuth.FailureSplit.no_even_diff

