import RefTracks
set_option autoImplicit false
namespace Knuth.Reference
variable {V E : Type} (G : Digraph V E) (r : V) [DecidableEq V]
local notation "Head" => {y : V // y ≠ r}
local notation "Tree" => ParentMap G r
variable (p : ParentMap G r) (x : {y : V // y ≠ r}) (e : {d : E // G.head d = x.val})
local notation "z₀" => G.tail (Subtype.val (p x))
local notation "H" => auxGraph G r z₀
local notation "small" => ParentMap H x.val
local notation "tiny" => {y : V // y ≠ x.val}
local notation "P" => toAux G r x.val z₀ p
local notation "up" => fromAux G r x e z₀
local notation "ι" => (Subtype.mk r (Ne.symm (Subtype.property x)) : {y : V // y ≠ x.val})


/-- Common seam operation.  On the lifted tree the pivot lies between
    the new root and the bridge.  Its new predecessor is below the old
    root in H.  The only certificate not carried unchanged is the pivot's. -/
theorem run_repair (rt : G.tail e.val = r)
    (b : small) (gb : GrayFrom H x.val b) (fb : Faithful H x.val P b)
    (j : Head) (jx : j ≠ x) (g : {d : E // G.head d = j.val})
    (neq : up b j ≠ g) (pre : Below H x.val b r (G.tail g.val))
    (jr : Joint H x.val P b j.val r)
    (unique : ∀ i : tiny, b i ≠ P i → Joint H x.val P b i.val r → i.val = j.val)
    (pivot : ∀ X : Tree, X x = p x → X j = g →
      (∀ i, i ≠ x → i ≠ j → X i = up b i) →
      X j ≠ p j → Joint G r p X j.val (G.tail (p j).val)) :
    ∃ X, Seam G r x e (p x) X ∧ Faithful G r p X := by
  have hb := gray_valid H x.val gb
  have t := aux_valid G r p x e rt b hb
  have last := bridge_tail G r p x b j.property (joint_right H x.val jr)
  have oldLast := old_before G r p x e b hb last .refl
  have oldFirst := old_before G r p x e b hb (valid_below H x.val b hb j.val) last
  obtain ⟨X,hx,xx,mov,xj,same⟩ := repair G r (up b) t x j jx e (p x)
    (chosen_at_fromAux G r x e z₀ b) g neq (old_avoid G r p x e b pre)
    oldFirst oldLast
  obtain ⟨l,nd,cov,adj,hd⟩ := gb
  obtain ⟨tl,rfl⟩ := List.head?_eq_some_iff.mp hd
  refine ⟨X,⟨hx,xx,b,tl,nd,cov,adj,mov⟩,?_⟩
  intro i n
  have ix : i ≠ x := by rintro rfl; exact n xx
  by_cases ij : i = j
  · subst i
    exact pivot X xx xj same n
  · exact unchanged_gap G r p x e b fb j jr unique X same i n ix ij

/-- If the original head is not on a reference cycle, the new reference
    path fails to reach r.  The last mismatch before the bridge closes
    the artificial cycle. Reinstalling that mismatch repairs the seam. -/
theorem off_seam (rt : G.tail e.val = r) (inj : Injective G r p)
    (solver : Solve H x.val P) (live : ∃ b, Valid H x.val b)
    (off : ¬ Below H x.val P x.val r) :
    ∃ X, Seam G r x e (p x) X ∧ Faithful G r p X := by
  obtain ⟨b,gb,fb,_⟩ := solver live _ .refl
  rcases last_gap H x.val (p := P) (gray_valid H x.val gb) r with yes | ⟨i,ne,d⟩
  · exact False.elim (off (joint_left H x.val yes))
  have ir := aux_gap_old G r p x b i ne
  let j : Head := ⟨i.val,ir⟩
  have jx : j ≠ x := fun eq => i.property (congrArg Subtype.val eq)
  have oldNe : up b j ≠ p j := mt (aux_match G r p x e b i ir).mpr ne
  have after := (gap_forward H x.val (aux_inj G r p x inj) fb i ne
    (joint_left H x.val d)).2
  rw [aux_tail G r p x p i ir] at after
  apply run_repair G r p x e rt b gb fb j jx (p j) oldNe (joint_right H x.val after) d
  · intro k nk h
    have eq := gap_disjoint H x.val nk ne h d
    exact congrArg Subtype.val eq
  · exact fun _ _ h _ bad => False.elim (bad h)

end Knuth.Reference
#print axioms Knuth.Reference.off_seam

