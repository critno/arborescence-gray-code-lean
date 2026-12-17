import EndpointRotation
import OuterNeighbor
set_option autoImplicit false
namespace Knuth
variable {V E : Type} (G : Digraph V E) (r : V) [DecidableEq V] [DecidableEq E]
local notation "Tree" => ParentMap G r
local notation "Head" => {y : V // y ≠ r}


/-- Longest initial run of rows. The second disjunct witnesses a genuine
    single-copy state immediately after this run. -/
structure FirstRun (x : Head) (f : {d : E // G.head d = x.val}) (Q S : List Tree) : Prop where
  rows : ∀ t ∈ S, t x = f
  rest : S = Q ∨ ∃ tail first, Q = S ++ tail ∧ tail.head? = some first ∧ first x ≠ f

omit [DecidableEq V] [DecidableEq E] in
theorem maximal_run {A : Type} (row : A → Prop) (Q : List A) :
    ∃ S : List A, (∀ a ∈ S, row a) ∧
      (S = Q ∨ ∃ tail first, Q = S ++ tail ∧ tail.head? = some first ∧ ¬row first) := by
  classical
  induction Q with
  | nil => exact ⟨[],by simp,Or.inl rfl⟩
  | cons a Q ih =>
    by_cases ra : row a
    · obtain ⟨S,s,h⟩ := ih
      refine ⟨a::S,?_,?_⟩
      · intro b hb
        rcases List.mem_cons.mp hb with eq|m
        · exact eq.symm ▸ ra
        · exact s _ m
      · rcases h with e|⟨l,b,e,hd,hb⟩
        · exact Or.inl (by rw [e])
        · exact Or.inr ⟨l,b,by rw [e];rfl,hd,hb⟩
    · exact ⟨[],by simp,Or.inr ⟨a::Q,a,rfl,rfl,ra⟩⟩

omit [DecidableEq V] [DecidableEq E] in
theorem first_run_exists (x : Head) (f : {d : E // G.head d = x.val}) (Q : List Tree) :
    ∃ S, FirstRun G r x f Q S := by
  obtain ⟨S,h,t⟩ := maximal_run (fun a : Tree => a x = f) Q
  exact ⟨S,h,t⟩

omit [DecidableEq V] [DecidableEq E] in
theorem exchange_different {a b : Tree} (ex : Exchange G r a b) : b ≠ a := by
  rintro rfl
  obtain ⟨_,ne,_⟩ := ex
  exact ne rfl

variable {vs : List V} {n : Nat} {p : List E} {x : {y : V // y ≠ r}}
variable {e f : {d : E // G.head d = x.val}} {Q : List (ParentMap G r)} {Y q : ParentMap G r}
namespace FailureSplit
variable (B : FailureSplit G r vs n p x e f Q Y q)
include B

/-- When a seam lands in the initial row run of the deletion ordering,
    every allowed-start neighbour must be exactly that seam. The allowed
    neighbour need not lie in the same run. -/
theorem unique_allowed_neighbour (S : List Tree) (run : FirstRun G r x f Q S)
    (X : Tree) (seamX : Seam G r x e f X) (sx : X ∈ S)
    (N : Tree) (vn : Valid G r N) (pn : Extends G r N p) (yn : Exchange G r Y N) :
    N = X := by
  classical
  have xy := B.seam_different G r X seamX
  have ny := exchange_different G r yn
  have nf := B.any_path G r N pn
  have nm := B.contains G r N vn nf
  have nr := (rowFlag_iff G r x f N).mpr nf
  have qr := (rowFlag_iff G r x f q).mpr B.last
  have sr : ∀ t ∈ S, rowFlag G r x f t = true := fun t ht =>
    (rowFlag_iff G r x f t).mpr (run.rows _ ht)
  apply Classical.byContradiction
  intro nx
  have blockY := B.no_splice_rev G r Y X B.path seamX
  have blockN := B.no_splice_rev G r N X pn seamX
  rcases run.rest with eq | ⟨tail,first,eq,th,sf⟩
  · subst S
    have h := Twins.inside_neighbor (Exchange G r) (fun _ _ => exchange_symm G r)
      (rowFlag G r x f) Q [] Y X N q q B.start B.finish sx nm xy ny nx yn sr
      (by simpa using B.order.2.2) (by simpa using B.order.1)
      rfl [q] ⟨rfl,rfl,trivial⟩ (by
        intro t ht
        obtain rfl := List.mem_singleton.mp ht
        exact ⟨List.mem_cons_self,qr⟩)
    rw [List.append_nil] at h
    exact h.elim blockY blockN
  · subst Q
    have sh : S.head? = some Y := by
      cases S with
      | nil => contradiction
      | cons a _ => exact B.start
    have sf' : rowFlag G r x f first = false := by
      cases h : rowFlag G r x f first
      · rfl
      exact False.elim (sf ((rowFlag_iff G r x f first).mp h))
    obtain ⟨walk,h,m⟩ := B.row_trip G r q Y (B.valid_last G r) (B.valid_first G r) B.last B.first
    have sp := Twins.neighbor_splice (Exchange G r) (fun _ _ => exchange_symm G r)
      (rowFlag G r x f) S tail Y X first q sh sx xy sr th sf'
      (last_of_nonempty_append B.finish th) qr B.order.2.2 B.order.1 N nr nm ny nx yn walk h m
    exact sp.elim blockY blockN

theorem off_path_forces_seam (S : List Tree) (run : FirstRun G r x f Q S)
    (X : Tree) (seamX : Seam G r x e f X) (sx : X ∈ S)
    (y : Head) (off : y.val ∉ p.map G.head) :
    Extends G r X p ∧ Exchange G r Y X := by
  obtain ⟨_,w,_,_⟩ := B.fail.maximal
  obtain ⟨N,vn,pn,yn⟩ := path_neighbour G r vs B.fail.nd B.fail.cover B.fail.reduced w
    Y (B.valid_first G r) B.path y off
  obtain rfl := B.unique_allowed_neighbour G r S run X seamX sx N vn pn yn
  exact ⟨pn,yn⟩

end FailureSplit
end Knuth
#print axioms Knuth.FailureSplit.unique_allowed_neighbour
#print axioms Knuth.FailureSplit.off_path_forces_seam

