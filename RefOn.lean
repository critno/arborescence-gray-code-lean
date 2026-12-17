import RefOff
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


/-- Along an unchanged part of the rotor, neither exceptional head is crossed. -/
theorem keep_piece (t X : Tree) (ht : Valid G r t)
    (tx : G.tail (t x).val = r) (j : Head)
    (same : ∀ i, i ≠ x → i ≠ j → X i = t i)
    {a y : V} (na : a ≠ r) (path : Joint G r p t a y)
    (side : Below G r t j.val a ∨ Below G r t y (G.tail (t j).val)) :
    Joint G r p X a y := by
  induction path with
  | refl => exact .refl
  | step i eq d ih =>
    have step : Below G r t (G.tail (p i).val) i.val := .step i (by rw [eq]; exact .refl)
    have ix : i ≠ x := by
      intro u
      subst i
      have old := joint_right G r d
      rw [← eq,tx] at old
      exact na (end_root G r t old)
    have ij : i ≠ j := by
      intro u
      subst i
      apply no_return G r t ht j
      rcases side with h | h
      · rw [eq]; exact below_trans G r t h (joint_right G r d)
      · exact h
    exact .step i ((same i ix ij).trans eq)
      (ih (side.imp_right (below_trans G r t step)))

/-- The reference path in H runs x ... j ... z → r. Cutting it just
    before j and reinstalling z → x gives the certificate for j. -/
theorem rotor_gap (rt : G.tail e.val = r)
    (b : small) (hb : Valid H x.val b) (br : Joint H x.val P b x.val r)
    (j : Head) (jx : j ≠ x) (jr : Below H x.val P j.val r)
    (X : Tree) (xx : X x = p x)
    (same : ∀ i, i ≠ x → i ≠ j → X i = up b i) :
    Joint G r p X j.val (G.tail (p j).val) := by
  let i : tiny := ⟨j.val,fun eq => jx (Subtype.ext eq)⟩
  have start := prefix_joint G r p x b br
  have jz := bridge_tail G r p x P j.property jr
  obtain ⟨front,back⟩ := split_joint H x.val P start jz
  have bef := joint_strip H x.val i front i.property
  have prev : Joint H x.val P b x.val (G.tail (p j).val) := by
    have h := bef.2
    rw [aux_tail G r p x p i j.property] at h
    exact h
  have sameJ : up b j = p j := (aux_match G r p x e b i j.property).mp bef.1
  have before : Below H x.val b (G.tail (p j).val) z₀ := by
    have one : Below H x.val b (G.tail (p j).val) j.val := by
      apply Below.step i
      rw [bef.1,aux_tail G r p x p i j.property]
      exact .refl
    exact below_trans H x.val b one (joint_right H x.val back)
  have oldFront := old_joint_before G r p x e b hb prev before
  have oldBack := old_joint_before G r p x e b hb back .refl
  have tx : G.tail (up b x).val = r := by rw [chosen_at_fromAux,rt]
  have ht := aux_valid G r p x e rt b hb
  have after := keep_piece G r p x (up b) X ht tx j same j.property oldBack (Or.inl .refl)
  have before' := keep_piece G r p x (up b) X ht tx j same x.property oldFront
    (Or.inr (by rw [sameJ]; exact .refl))
  exact joint_trans G r (.step x xx after) before'

/-- Following any deletion-tree route toward z, the first violation of
    the suffix condition gives precisely the required entry edge. -/
theorem first_bad (t : Tree) (tx : t x = p x) (zr : z₀ ≠ r)
    {y : V} (hy : Reach G r t y) :
    Lane H x.val P r y ∨
      ∃ j : Head, j ≠ x ∧ Below H x.val P j.val r ∧ Lane H x.val P r (G.tail (t j).val) := by
  classical
  induction hy with
  | root => exact Or.inl .start
  | step i d ih =>
    rcases ih with low | found
    · by_cases ix : i = x
      · subst i
        rw [tx] at low
        have root : Below H x.val P z₀ r := .step ι (by rw [aux_bridge]; exact .refl)
        exact False.elim (zr (lane_legal H x.val low root))
      by_cases before : Below H x.val P i.val r
      · exact Or.inr ⟨i,ix,before,low⟩
      · let d : AuxArc G r := .inl ⟨(t i).val,fun eq => i.property ((t i).property.symm.trans eq)⟩
        have eq : (H).head d = i.val := (t i).property
        have legal : Below H x.val P ((H).head d) r → (H).head d = r :=
          fun h => False.elim (before (by rw [eq] at h; exact h))
        have hit : Lane H x.val P r ((H).head d) := .add d legal low
        rw [eq] at hit
        exact Or.inl hit
    · exact Or.inr found

theorem on_seam (rt : G.tail e.val = r) (ne : e ≠ p x)
    (two : Binary G r p) (solver : Solve H x.val P) (live : ∃ b, Valid H x.val b)
    (on : Below H x.val P x.val r)
    (row : ∃ t : Tree, Valid G r t ∧ t x ≠ e) :
    ∃ X, Seam G r x e (p x) X ∧ Faithful G r p X := by
  obtain ⟨b,gb,fb,mb⟩ := solver live r on
  have hb := gray_valid H x.val gb
  have br := faithful_on_root H x.val fb on
  have zr : z₀ ≠ r := fun eq => before_bridge G r p x b hb (by rw [eq]; exact .refl)
  obtain ⟨t,ht,nt⟩ := row
  have tx : t x = p x := Classical.byContradiction (fun q => nt (two x _ _ q ne))
  rcases first_bad G r p x t tx zr ((valid_iff_reach G r t).mp ht z₀) with path |
    ⟨j,jx,jr,leg⟩
  · exact False.elim (before_bridge G r p x b hb (mb _ path))
  have pre := mb _ leg
  have mid := (split_joint H x.val P br jr).2
  have nj : up b j ≠ t j := by
    intro eq
    have a := bridge_tail G r p x b j.property (joint_right H x.val mid)
    apply before_bridge G r p x b hb
    refine below_trans H x.val b ?_ a
    let i : tiny := ⟨j.val,fun h => jx (Subtype.ext h)⟩
    apply Below.step i
    rw [aux_aux_tail G r p x e b i j.property]
    rw [← eq] at pre
    exact pre
  apply run_repair G r p x e rt b gb fb j jx (t j) nj pre mid
  · exact fun i ni h => False.elim (no_gaps G r p x b br i ni h)
  · exact fun X xx _ same _ => rotor_gap G r p x e rt b hb br j jx jr X xx same
end Knuth.Reference
#print axioms Knuth.Reference.on_seam

