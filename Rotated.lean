import Gate
set_option autoImplicit false
namespace Knuth.SpineBook
variable {V E : Type} {G : Digraph V E} {r : V} [DecidableEq V]
local notation "Tree" => ParentMap G r
local notation "Head" => {y : V // y ≠ r}
variable (K : SpineBook G r)


/-- Rotate the low coordinates behind the high ones, and freeze x.
    The new origin is the one-arc pivot, not the original default. -/
def rotRank (s t : Nat) (i : Head) := if K.rank i ≤ s then t + K.rank i else K.rank i

def shifted (x : Head) (e : {d : E // G.head d = x.val}) (m : E → Bool) (s t : Nat) :
    SpineBook G r where
  base := K.pivot x e
  rank := K.rotRank s t
  thresh := fun i g =>
    if i = x then some 0
    else if K.rank i ≤ s then
      if m g.val then none else some (t + capAt s (K.thresh i g))
    else if (K.thresh i g).getD t < t then some ((K.thresh i g).getD t)
    else some (t + s)

namespace Gate
variable {K : SpineBook G r} {I : List {y : V // y ≠ r}} {x : {y : V // y ≠ r}}
variable {e : {g : E // G.head g = x.val}} {s t : Nat}
variable (J : K.Gate I x e s t)
include J
local notation "pivot" => K.pivot x e

variable {m : E → Bool}
local notation "shift" => K.shifted x e m s t
local notation "rot" => K.rotRank s t


omit [DecidableEq V] in
theorem rotated_order : ∃ L : List Head, (∀ i, i ∈ L ↔ i ∈ I) ∧ L.Pairwise (fun i j => rot i < rot j) := by
  obtain ⟨A,B,eq,l,h⟩ := split_sorted K.rank s I J.sorted
  have sorted := J.sorted
  rw [eq,List.pairwise_append] at sorted
  refine ⟨B ++ A,fun i => by rw [eq,List.mem_append,List.mem_append,or_comm],?_⟩
  apply List.pairwise_append.mpr
  refine ⟨List.Pairwise.imp_of_mem ?_ sorted.2.1,List.Pairwise.imp_of_mem ?_ sorted.1,?_⟩
  · intro i j mi mj lt
    simp only [rotRank,if_neg (Nat.not_le_of_gt (h i mi)),if_neg (Nat.not_le_of_gt (h j mj))]
    exact lt
  · intro i j mi mj lt
    simp only [rotRank,if_pos (l i mi),if_pos (l j mj)]
    omega
  · intro i mi j mj
    have ri := (J.range i (by rw [eq];exact List.mem_append_right _ mi)).2
    have rj := (J.range j (by rw [eq];exact List.mem_append_left _ mj)).1
    simp only [rotRank,if_pos (l j mj),if_neg (Nat.not_le_of_gt (h i mi))]
    omega

theorem shifted_order (m : E → Bool) :
    ∃ L, Starts (Exchange G r) (K.shifted x e m s t |>.Legal I) pivot L := by
  obtain ⟨A,mem,sorted⟩ := J.rotated_order
  obtain ⟨L,o⟩ := (K.shifted x e m s t).chain_order J.finite A sorted
  refine ⟨L,o.hd,o.nd,o.adj,?_⟩
  intro a
  rw [o.mem]
  exact ⟨fun v => SpineBook.weaken _ v (fun i => (mem i).mp),
    fun v => SpineBook.weaken _ v (fun i => (mem i).mpr)⟩

omit J in
theorem frozen {a : Tree} (good : (shift).Legal I a) : a x = e := by
  have he : a x = (K.pivot x e) x := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨j,lt,le,_⟩ := (good x ne).2 0 (by simp [shifted])
    exact Nat.not_le_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) lt) le
  exact he.trans (replace_at G r _ _ _)

omit J in
theorem active_low {a : Tree} (good : (shift).Legal I a) (ne : a ≠ pivot) :
    K.Active a s := by
  obtain ⟨i,_,diff,free⟩ := (shift).final_change good ne
  by_cases ix : i = x
  · subst i;simp [shifted] at free
  by_cases lo : K.rank i ≤ s
  · refine ⟨i,lo,?_⟩
    intro eq
    exact diff (eq.trans (replace_away G r _ _ _ _ ix).symm)
  simp only [shifted,if_neg ix,if_neg lo] at free
  split at free <;> contradiction

omit [DecidableEq V] in
theorem high_finite {i : Head} (im : i ∈ I) (ix : i ≠ x)
    {g : {d : E // G.head d = i.val}} (ne : g ≠ K.base i) :
    ∃ h, K.thresh i g = some h := by
  cases q : K.thresh i g with
  | none => exact False.elim (ix (J.unique i im g ne q).1)
  | some h => exact ⟨h,rfl⟩

end Gate
end Knuth.SpineBook
#print axioms Knuth.SpineBook.Gate.shifted_order

