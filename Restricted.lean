import Layer
set_option autoImplicit false
namespace Knuth.Layer
variable {V E : Type} {G : Digraph V E} {r : V} [DecidableEq V]
local notation "Tree" => ParentMap G r
local notation "Head" => {y : V // y ≠ r}
variable {U : ParentMap G r} {I : List {v : V // v ≠ r}} {level : V → Nat}
variable (L : Layer G r U I level)
include L

theorem free (a : Tree) (onsp : On G r U I a)
    {v : V} (z : level v = 0) : Reach G r a v := by
  have hv := (valid_iff_reach G r U).mp L.valid v
  induction hv with
  | root => exact .root
  | step k _ ih =>
    have off : k ∉ I := fun m => Nat.ne_of_gt (L.positive m) z
    have fixed : a k = U k := Classical.byContradiction (fun h => off (onsp k h))
    exact .step k (by rw [fixed];exact ih ((L.flat k off).trans z))

/-- Relative to a contracted chain all level-zero attachments are free.
    This also handles a single forbidden root label in a deletion graph. -/
theorem restricted_suff (a : Tree) (onsp : On G r U I a)
    (rule : ∀ i, a i ≠ U i → level (G.tail (a i).val) ≠ 0 →
      ∃ j, level i.val < level j.val ∧ level j.val ≤ level (G.tail (a i).val) ∧ a j ≠ U j) :
    Valid G r a := by
  obtain ⟨cap,bd⟩ := finite_cap (fun i : Head => level i.val) I
  have go : ∀ n, ∀ i, a i ≠ U i → cap ≤ n + level i.val → Reach G r a i.val := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro i ne sz
      apply Reach.step i
      by_cases eq : level (G.tail (a i).val) = 0
      · exact L.free a onsp eq
      obtain ⟨j,ij,jt,jn⟩ := rule i ne eq
      apply L.from_active a onsp j jn _ jt
      intro k kn jk
      have upper : level k.val ≤ cap := bd k (onsp k kn)
      exact ih (cap - level k.val) (by omega) k kn (by omega)
  apply (valid_iff_reach G r _).mpr
  intro v
  have hv := (valid_iff_reach G r U).mp L.valid v
  induction hv with
  | root => exact .root
  | step k _ ih =>
    by_cases eq : a k = U k
    · exact .step k (by rw [eq];exact ih)
    exact go cap k eq (by omega)

def restricted (U : Tree) (level : V → Nat) (ok : E → Bool) : SpineBook G r where
  base := U
  rank := fun i => level i.val
  thresh := fun _ g =>
    if ok g.val then if level (G.tail g.val) = 0 then none else some (level (G.tail g.val))
    else some 0

theorem restricted_iff (ok : E → Bool)
    (back : ∀ i ∈ I, ∀ g : {d : E // G.head d = i.val},
      g ≠ U i → ok g.val = true → level (G.tail g.val) ≠ 0 → level i.val ≤ level (G.tail g.val))
    (a : Tree) :
    (restricted U level ok).Legal I a ↔
      On G r U I a ∧ Valid G r a ∧ ∀ i, a i ≠ U i → ok (a i).val = true := by
  constructor
  · intro h
    have onsp : On G r U I a := fun i ne => (h i ne).1
    have free' : ∀ i, a i ≠ U i → ok (a i).val = true := by
      intro i ne
      apply Classical.byContradiction
      intro no
      obtain ⟨j,lt,le,_⟩ := (h i ne).2 0 (by simp only [restricted,if_neg no])
      exact Nat.not_le_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) lt) le
    refine ⟨onsp,L.restricted_suff a onsp ?_,free'⟩
    intro i ne nz
    exact (h i ne).2 _ (by simp only [restricted,if_pos (free' i ne),if_neg nz])
  · rintro ⟨onsp,v,free'⟩ i ne
    have m := onsp i ne
    refine ⟨m,?_⟩
    intro k hk
    have o := free' i ne
    simp only [restricted,if_pos o] at hk ⊢
    by_cases z : level (G.tail (a i).val) = 0
    · rw [if_pos z] at hk;contradiction
    rw [if_neg z] at hk
    obtain rfl := Option.some.inj hk
    have own : Avoid G r a i (G.tail (a i).val) :=
      agree_ancestors_avoids G r a a v i (fun _ _ => rfl) (validDepth_depth G r a v _)
        (Nat.lt_of_succ_le (Nat.le_of_eq (validDepth_pred G r a v i)))
    exact L.active_on_avoid a onsp i m own (back i m _ ne o z)

end Knuth.Layer
#print axioms Knuth.Layer.restricted_iff

