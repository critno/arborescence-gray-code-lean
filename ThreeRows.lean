import SeamPinning
import CrossSeparator
set_option autoImplicit false
namespace Knuth
variable {V E : Type} (G : Digraph V E) (r : V) [DecidableEq V] [DecidableEq E]
local notation "Tree" => ParentMap G r
local notation "Head" => {y : V // y ≠ r}


/-- The three-row alternative in the non-spanning case. -/
structure ThreeRows (vs : List V) (n : Nat) (p : List E) (x : Head)
    (e f : {d : E // G.head d = x.val}) (Y X q : Tree) : Prop where
  split : FailureSplit G r vs n p x e f [Y,X,q] Y q
  term : Terminal G r p x.val
  fixed : ∀ t, Valid G r t → t x = f → Extends G r t p
  binary : ∀ g : {d : E // G.head d = x.val}, g = e ∨ g = f
  joinable : Seam G r x e f X
  cut : RowCut G r x f X Y q

variable {vs : List V} {n : Nat} {p : List E} {x : {y : V // y ≠ r}}
variable {e f : {d : E // G.head d = x.val}} {Q : List (ParentMap G r)} {Y q : ParentMap G r}
namespace FailureSplit
variable (B : FailureSplit G r vs n p x e f Q Y q)
include B

/-- Even if the candidate is not adjacent to the prescribed start, a
    failed join *at an allowed start* separates the two end trees. -/
theorem allowed_seam_cut (S : List Tree) (run : FirstRun G r x f Q S)
    (X : Tree) (s : Seam G r x e f X) (sx : X ∈ S)
    (sel : Extends G r X p) : RowCut G r x f X Y q := by
  classical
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
  have xy := B.seam_different G r X s
  have qx : q ≠ X := by
    intro he
    subst X
    exact B.seam_off_last G r q s sel rfl
  obtain ⟨walk,h,m⟩ := B.row_trip G r q Y (B.valid_last G r) (B.valid_first G r) B.last B.first
  rcases Twins.x_separates (Exchange G r) (fun _ _ => exchange_symm G r)
      (rowFlag G r x f) S D Y X q sh sx xy
      (fun t ht => (rowFlag_iff G r x f t).mpr (run.rows _ ht))
      first B.finish ((rowFlag_iff G r x f q).mpr B.last) B.order.2.2 B.order.1 walk h m
      with sy | sw | sep
  · exact False.elim (B.no_splice_rev G r Y X B.path s sy)
  · exact False.elim (B.no_splice_rev G r X X sel s sw)
  refine ⟨s.1,s.2.1,xy,qx,?_⟩
  rintro ⟨w,wh,wt,wa,wm⟩
  have xm := sep w ⟨wh,wt,wa⟩ (fun t ht =>
    ⟨B.contains G r t (wm t ht).1 (wm t ht).2.1,(rowFlag_iff G r x f t).mpr (wm t ht).2.1⟩)
  exact (wm X xm).2.2 rfl

theorem terminal_is_head : ∃ m : Head, Terminal G r p m.val := by
  obtain ⟨m,w,_,st⟩ := B.fail.maximal
  have below := path_heads_above G r Y w B.path x (root_inside G r B.fail x e B.root)
  have nr : m ≠ r := by
    intro e0
    rw [e0] at below
    exact avoid_below_absurd G r Y x below .root
  exact ⟨⟨m,nr⟩,w,st⟩

/-- All conclusions in this reduction refer to *original*, labelled
    incoming arcs, not to compressed or unlabelled row certificates. -/
theorem nonspanning_three (S : List Tree) (run : FirstRun G r x f Q S)
    (inside : ∀ X, Seam G r x e f X → X ∈ S)
    (y : Head) (off : y.val ∉ p.map G.head) :
    ∃ X, Q = [Y,X,q] ∧ ThreeRows G r vs n p x e f Y X q := by
  obtain ⟨X,s⟩ := B.seam G r
  have sx := inside X s
  have sel := (B.off_path_forces_seam G r S run X s sx y off).1
  have cut := B.allowed_seam_cut G r S run X s sx sel
  obtain ⟨m,term⟩ := B.terminal_is_head G r
  have xm : x = m := by
    apply Classical.byContradiction
    intro ne
    exact B.cut_not_path G r m ne term X cut sel
  subst m
  obtain ⟨all,eq⟩ := B.row_as_start G r term.1 S run inside y off
  have rows := run.rows
  rw [eq] at rows
  have three := B.row_all_three G r all rows X s
  have leaf := terminal_neighbour_leaf G r q q (B.valid_last G r) (B.valid_last G r)
    (Or.inl rfl) x term (all q (B.valid_last G r) B.last)
  exact ⟨X,three,three ▸ B,term,all,B.last_leaf_binary G r leaf,s,cut⟩

end FailureSplit
end Knuth
#print axioms Knuth.FailureSplit.allowed_seam_cut
#print axioms Knuth.FailureSplit.nonspanning_three

