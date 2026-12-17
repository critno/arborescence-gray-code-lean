import RefFuel
set_option autoImplicit false
namespace Knuth.Reference
variable {V E : Type} (G : Digraph V E) (r : V) [DecidableEq V]
local notation "Head" => {y : V // y ≠ r}
local notation "Tree" => ParentMap G r

theorem lower_depth (t : Tree) (ht : Valid G r t) {a b : V}
    (d : Below G r t a b) : validDepth G r t ht a ≤ validDepth G r t ht b := by
  induction d with
  | refl => exact Nat.le_refl _
  | step i _ ih =>
    have h := validDepth_pred G r t ht i
    omega

theorem no_return (t : Tree) (ht : Valid G r t) (i : Head)
    (d : Below G r t i.val (G.tail (t i).val)) : False := by
  have h := lower_depth G r t ht d
  have l := validDepth_pred G r t ht i
  omega

theorem no_before (t : Tree) (ht : Valid G r t) (x j : Head) {a : V}
    (u : Below G r t x.val j.val) (v : Avoid G r t x a) :
    Avoid G r t j a := by
  rcases reach_avoid_or_below G r t j ((valid_iff_reach G r t).mp ht a) with k | k
  · exact k
  · exact False.elim (avoid_below_absurd G r t x (below_trans G r t u k) v)

theorem avoiding_repair (t : Tree) (ht : Valid G r t) (x j : Head) (ne : j ≠ x)
    (g : {d : E // G.head d = j.val})
    (pre : Avoid G r t x (G.tail g.val)) (first : Below G r t x.val j.val)
    {y : V} (path : Below G r t j.val y) : Avoid G r (replace G r t j g) x y := by
  have before := no_before G r t ht x j first pre
  induction path with
  | refl =>
    exact .step j ne (by rw [replace_at]; exact other_avoid_transport G r t x j g pre before)
  | step i path ih =>
    have ni : i ≠ j := by
      rintro rfl
      exact no_return G r t ht _ path
    have nx : i ≠ x := by
      rintro rfl
      exact no_return G r t ht _ (below_trans G r t first path)
    exact .step i nx (by rw [replace_away _ _ _ _ _ _ ni]; exact ih)

/-- The only graph mutation in the nonempty seam: one real exchange in
    the auxiliary lift, then project the root arc back to the reference. -/
theorem repair (t : Tree) (ht : Valid G r t) (x j : Head) (ne : j ≠ x)
    (e f : {d : E // G.head d = x.val}) (tx : t x = e)
    (g : {d : E // G.head d = j.val}) (neq : t j ≠ g)
    (pre : Avoid G r t x (G.tail g.val)) (first : Below G r t x.val j.val)
    (last : Below G r t j.val (G.tail f.val)) :
    ∃ X : Tree, Valid G r X ∧ X x = f ∧ Exchange G r (replace G r X x e) t ∧
      X j = g ∧ ∀ i, i ≠ x → i ≠ j → X i = t i := by
  let w := replace G r t j g
  have hw := valid_replace_of_avoid G r t j g ht (no_before G r t ht x j first pre)
  have valid := valid_replace_of_avoid G r w x f hw
    (avoiding_repair G r t ht x j ne g pre first last)
  have wx : w x = e := (replace_away G r t j g x (Ne.symm ne)).trans tx
  refine ⟨_,valid,replace_at _ _ _ _ _,?_,?_,?_⟩
  · have back : replace G r (replace G r w x f) x e = w := by
      rw [← wx]
      exact replace_restore G r w x f
    rw [back]
    exact exchange_symm G r (exchange_replace G r t j g (fun h => neq (Subtype.ext h)))
  · rw [replace_away _ _ _ _ _ _ ne]
    exact replace_at _ _ _ _ _
  · intro i ix ij
    rw [replace_away _ _ _ _ _ _ ix]
    exact replace_away G r t j g i ij

/-- Families of non-root states reachable without crossing the deleted
    root head. Each step is implemented by one reparenting if necessary. -/
def Free (x : Head) (y : V) : Prop := ∃ t, Valid G r t ∧ Avoid G r t x y

theorem free_step (x j : Head) (ne : j ≠ x)
    (g : {d : E // G.head d = j.val}) (h : Free G r x (G.tail g.val)) :
    Free G r x j.val := by
  obtain ⟨t,ht,d⟩ := h
  rcases reach_avoid_or_below G r t x ((valid_iff_reach G r t).mp ht j.val) with k | k
  · exact ⟨t,ht,k⟩
  · have valid := valid_replace_of_avoid G r t j g ht (no_before G r t ht x j k d)
    exact ⟨_,valid,avoiding_repair G r t ht x j ne g d k .refl⟩

theorem free_tail_produces_row (x : Head) (e f : {d : E // G.head d = x.val})
    (ne : e ≠ f) (h : Free G r x (G.tail f.val)) :
    ∃ t : Tree, Valid G r t ∧ t x ≠ e := by
  obtain ⟨t,ht,d⟩ := h
  exact ⟨_,valid_replace_of_avoid G r t x f ht d,
    fun eq => ne (eq.symm.trans (replace_at G r t x f))⟩

end Knuth.Reference
#print axioms Knuth.Reference.repair
#print axioms Knuth.Reference.free_step

