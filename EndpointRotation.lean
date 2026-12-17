import FailureSplit
import Penultimate
set_option autoImplicit false
namespace Knuth
variable {V E : Type} (G : Digraph V E) (r : V) [DecidableEq V] [DecidableEq E]
local notation "Tree" => ParentMap G r
local notation "Head" => {y : V // y ≠ r}


omit [DecidableEq V] [DecidableEq E] in
theorem hd_of_append_nonempty {A : Type} {L R : List A} {a b : A}
    (hd : (L ++ R).head? = some a) (tl : L.getLast? = some b) :
    L.head? = some a := by
  cases L
  · cases tl
  exact hd

omit [DecidableEq V] [DecidableEq E] in
theorem last_of_nonempty_append {A : Type} {L R : List A} {a b : A}
    (tl : (L ++ R).getLast? = some a) (hd : R.head? = some b) :
    R.getLast? = some a := by
  rw [List.getLast?_append] at tl
  cases h : R.getLast? with
  | none =>
    obtain rfl := List.getLast?_eq_none_iff.mp h
    cases hd
  | some c =>
    rw [h] at tl
    exact tl

omit [DecidableEq E] in
theorem rotate_deletion {x : Head} {e : {d : E // G.head d = x.val}}
    (L R : List Tree) (Z q : Tree) (base : DeletionOrder G r x e (L ++ R))
    (lz : L.getLast? = some Z) (rq : R.getLast? = some q) (edge : Exchange G r Z q) :
    DeletionOrder G r x e (L ++ R.reverse) := by
  have np := List.pairwise_append.mp base.1
  have ap := adjacent_append_parts L R base.2.2
  refine ⟨List.pairwise_append.mpr ⟨np.1,List.pairwise_reverse.mpr
    (np.2.1.imp fun h => Ne.symm h),fun a ha b hb => np.2.2 a ha b (List.mem_reverse.mp hb)⟩,
    ?_,adjacent_append _ _ ap.1 (adjacent_reverse (fun _ _ => exchange_symm G r) R ap.2.1) ?_⟩
  · intro a
    simpa only [List.mem_append,List.mem_reverse] using base.2.1 a
  · intro a b ha hb
    rw [List.head?_reverse,rq] at hb
    obtain rfl := Option.some.inj (lz.symm.trans ha)
    obtain rfl := Option.some.inj hb
    exact edge

variable {vs : List V} {n : Nat} {p : List E} {x : {y : V // y ≠ r}}
variable {e f : {d : E // G.head d = x.val}} {Q : List (ParentMap G r)} {Y q : ParentMap G r}
namespace FailureSplit
variable (B : FailureSplit G r vs n p x e f Q Y q)
include B

/-- Even after any Pósa rotation that fixes the initial tree, the last
    coordinate at x has to be f; otherwise the free-start splice succeeds. -/
theorem endpoint_fixed (L : List Tree) (A : Tree) (base : DeletionOrder G r x e L)
    (start : L.head? = some Y) (finish : L.getLast? = some A) : A x = f := by
  obtain ⟨l,rfl⟩ := List.head?_eq_some_iff.mp start
  exact (fixed_root_choice G r B.fail x e B.root Y l B.path base A finish).symm.trans B.first

/-- The predecessor of the last tree also uses f. This is not automatic:
    its two copies are where the missing final singleton is inserted. -/
theorem penultimate_fixed (L : List Tree) (Z : Tree) (eq : Q = L ++ [q])
    (last : L.getLast? = some Z) : Z x = f := by
  classical
  subst Q
  have hd := hd_of_append_nonempty B.start last
  have zv := (B.order.2.1 Z).mp (List.mem_append_left [q] (List.mem_of_getLast? last))
  let g := Z x
  obtain ⟨sol,live⟩ := B.auxiliary G r g zv.2
  obtain ⟨X,s⟩ := seam_exists G r x e g B.root sol live Z zv.1 rfl
  obtain ⟨walk,wh,we,wa,wm⟩ := row_walk_exists G r vs B.fail.nd B.fail.cover x g Z X
    zv.1 s.1 rfl s.2.1
  apply Classical.byContradiction
  intro bad
  have single : ∀ t : Tree, t x = f → rowFlag G r x g t = false := by
    intro t tf
    cases h : rowFlag G r x g t
    · rfl
    exact False.elim (bad (((rowFlag_iff G r x g t).mp h).symm.trans tf))
  have front : Front G r x g (L ++ [q]) false Y X :=
    single_last_splice (Exchange G r) (fun _ _ => exchange_symm G r)
      (rowFlag G r x g) L walk Y Z q X hd last B.order.2.2 B.order.1
      (single Y B.first) (single q B.last) wh we wa (by
        intro t ht
        obtain ⟨v,tx⟩ := wm t ht
        exact ⟨(B.order.2.1 t).mpr ⟨v,fun te => zv.2 (tx.symm.trans te)⟩,
          (rowFlag_iff G r x g t).mpr tx⟩)
  exact all_starts_blocked G r B.fail x e g B.root zv.2 _ B.order Y X B.path s front

/-- No last tree of a deletion order from an allowed start can be changed
    at x to a third label g. Non-penultimate positions are first rotated. -/
theorem last_no_third (Z : Tree) (zm : Z ∈ Q) (edge : Exchange G r Z q) : Z x = f := by
  apply Classical.byContradiction
  intro nz
  have zq : Z ≠ q := by intro eq; subst Z; exact nz B.last
  obtain ⟨pre,tail,eq⟩ := List.append_of_mem zm
  let L := pre ++ [Z]
  have lz : L.getLast? = some Z := List.getLast?_concat
  have parts : Q = L ++ tail := by simp [L,eq,List.append_assoc]
  have tl := B.finish
  rw [parts] at tl
  cases tail with
  | nil =>
    rw [List.append_nil,lz] at tl
    exact zq (Option.some.inj tl)
  | cons D rest =>
    have tq := last_of_nonempty_append tl (show (D::rest).head? = some D from rfl)
    have base := B.order
    have hd := B.start
    rw [parts] at base hd
    have rotated := rotate_deletion G r L (D::rest) Z q base lz tq edge
    have rd : D x = f := B.endpoint_fixed G r _ D rotated
      (by rw [List.head?_append,hd_of_append_nonempty hd lz]; rfl)
      (by rw [List.getLast?_append,List.getLast?_reverse]; rfl)
    have zd : Exchange G r Z D := (adjacent_append_parts _ _ base.2.2).2.2 Z D lz rfl
    have dq : D = q := by
      funext k
      by_cases kx : k = x
      · subst k
        exact rd.trans B.last.symm
      exact Subtype.ext ((exchange_at_of_diff G r Z D x zd
        (fun h => nz (h.trans rd)) k kx).symm.trans (exchange_at_of_diff G r Z q x edge
        (fun h => nz (h.trans B.last)) k kx))
    subst D
    cases rest with
    | nil => exact nz (B.penultimate_fixed G r L Z parts lz)
    | cons a rest =>
      rw [List.getLast?_cons_cons] at tq
      exact (List.nodup_cons.mp (List.pairwise_append.mp base.1).2.1).1
        (List.mem_of_getLast? tq)

theorem last_forbids (g : {d : E // G.head d = x.val}) (ge : g ≠ e) (gf : g ≠ f) :
    ¬Valid G r (replace G r q x g) := by
  intro valid
  have m : replace G r q x g ∈ Q :=
    (B.order.2.1 _).mpr ⟨valid,fun eq => ge ((replace_at G r q x g).symm.trans eq)⟩
  have e0 : Exchange G r (replace G r q x g) q :=
    exchange_symm G r (exchange_replace G r q x g (fun eq =>
      gf ((Subtype.ext eq).symm.trans B.last)))
  exact gf ((replace_at G r q x g).symm.trans (B.last_no_third G r _ m e0))

theorem last_leaf_binary (leaf : Leaf G r q x) (g : {d : E // G.head d = x.val}) :
    g = e ∨ g = f := by
  by_cases a : g = e
  · exact Or.inl a
  right
  apply Classical.byContradiction
  intro b
  have ne : G.tail g.val ≠ x.val :=
    fun eq => (reduced_ne G r B.fail.reduced g.val).2 (g.property.trans eq.symm)
  exact B.last_forbids G r g a b (leaf_switch G r q (B.valid_last G r) x leaf g ne)

end FailureSplit
end Knuth
#print axioms Knuth.FailureSplit.penultimate_fixed
#print axioms Knuth.FailureSplit.last_no_third
#print axioms Knuth.FailureSplit.last_leaf_binary

