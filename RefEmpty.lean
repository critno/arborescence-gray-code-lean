import RefOn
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


/-- Transport a free vertex along a reference path in H.  An arrival at
    the old root resets the witness; all other edges avoid the cut x. -/
theorem free_transport (root : Free G r x r) {u y : V} (d : Below H x.val P u y)
    (h : Free G r x u) : Free G r x y := by
  induction d with
  | refl => exact h
  | step i d ih =>
    by_cases ir : i.val = r
    · rw [ir]
      exact root
    · rw [aux_tail G r p x p i ir] at ih
      exact free_step G r x ⟨i.val,ir⟩ (fun e => i.property (congrArg Subtype.val e)) _ ih

/-- If the removed edge is compulsory, the old reference root path
    survives in H, and is entirely outside the cut. -/
theorem free_prefix (root : Free G r x r) (block : ¬ Free G r x z₀)
    {s : V} (mark : Below G r p r s) : Free G r x s ∧ Below H x.val P r s := by
  induction mark with
  | refl => exact ⟨root,.refl⟩
  | step i d ih =>
    have ix : i ≠ x := by
      intro eq
      subst i
      exact block ih.1
    refine ⟨free_step G r x i ix (p i) ih.1,?_⟩
    let j : tiny := ⟨i.val,fun h => ix (Subtype.ext h)⟩
    apply Below.step j
    rw [aux_tail G r p x p j i.property]
    exact ih.2

theorem no_old (root : Free G r x r) (block : ¬ Free G r x z₀) {u : V}
    (ur : u ≠ r) (free : Free G r x u) : ¬ Below H x.val P u r := by
  intro d
  exact block (free_transport G r p x root (bridge_tail G r p x P ur d) free)

/-- A suffix starting strictly after r cannot first hit the cut.  At
    every step the forbidden head has only two possible labels: the
    root arc is illegal and its alternative would give a free z. -/
theorem free_lane (rt : G.tail e.val = r) (ne : e ≠ p x)
    (two : Binary G r p) (root : Free G r x r) (block : ¬ Free G r x z₀)
    {s : V} (sr : s ≠ r) (mark : Below G r p r s)
    {y : V} (path : Lane G r p s y) : Free G r x y ∧ Lane H x.val P s y := by
  have legalR : ∀ u, Lane G r p s u → u ≠ r := by
    intro u h eq
    subst u
    exact sr (lane_legal G r h mark).symm
  induction path with
  | start => exact ⟨(free_prefix G r p x root block mark).1,.start⟩
  | add d legal path ih =>
    have hr := legalR _ (.add d legal path)
    have hx : G.head d ≠ x.val := by
      intro eq
      let a : {g : E // G.head g = x.val} := ⟨d,eq⟩
      by_cases same : a = p x
      · have hd : d = (p x).val := congrArg Subtype.val same
        exact block (by rw [← hd]; exact ih.1)
      · have hd : d = e.val := congrArg Subtype.val (two x a e same ne)
        exact legalR _ path ((congrArg G.tail hd).trans rt)
    have free := free_step G r x ⟨G.head d,hr⟩ (fun q => hx (congrArg Subtype.val q))
      ⟨d,rfl⟩ ih.1
    have avoid := no_old G r p x root block hr free
    have ok : Below H x.val P (G.head d) s → G.head d = s := by
      intro h
      have q := old_below G r p x (p x) P h avoid
      rw [from_to_aux G r x (p x) z₀ p rfl] at q
      exact legal q
    exact ⟨free,Lane.add (G := H) (.inl ⟨d,hr⟩) ok ih.2⟩

theorem empty_faithful (b : small) (hb : Valid H x.val b)
    (fb : Faithful H x.val P b) (br : Joint H x.val P b x.val r) :
    Faithful G r p (up b) := by
  intro i n
  by_cases ix : i = x
  · subst i
    exact old_joint_before G r p x e b hb (prefix_joint G r p x b br) .refl
  · exact unchanged_gap G r p x e b fb x br
      (fun j h d => False.elim (no_gaps G r p x b br j h d))
      _ (fun _ _ _ => rfl) i n ix ix

theorem empty_marked (rt : G.tail e.val = r) (ne : e ≠ p x)
    (two : Binary G r p) (root : Free G r x r) (block : ¬ Free G r x z₀)
    (s : V) (mark : Below G r p r s) (b : small) (hb : Valid H x.val b)
    (fb : Faithful H x.val P b) (mb : Marked H x.val P b s)
    (ms : Below H x.val P x.val s) : Marked G r p (up b) s := by
  by_cases sr : s = r
  · subst s
    exact suffix_trivial G r (aux_valid G r p x e rt b hb)
  have lower := (free_prefix G r p x root block mark).2
  have hs := faithful_on_root H x.val fb ms
  have rb := joint_right H x.val (split_joint H x.val P hs lower).2
  have away : ¬ Below H x.val b s r :=
    fun h => before_bridge G r p x b hb
      (below_trans H x.val b rb (bridge_tail G r p x b sr h))
  intro y h
  have hy := (free_lane G r p x e rt ne two root block sr mark h).2
  exact old_below G r p x e b (mb y hy) away

theorem only_aux (rt : G.tail e.val = r) (ne : e ≠ p x)
    (inj : Injective G r p) (two : Binary G r p) (solver : Solve H x.val P)
    (empty : ¬ ∃ t : Tree, Valid G r t ∧ t x ≠ e) : Solve G r p := by
  intro live s mark
  obtain ⟨t,ht⟩ := live
  have tx : t x = e := Classical.byContradiction (fun n => empty ⟨t,ht,n⟩)
  have aux : ∃ b, Valid H x.val b := by
    refine ⟨toAux G r x.val z₀ t,?_⟩
    apply Classical.byContradiction
    intro no
    have valid := (e_tree_row_iff_not_aux G r x e (p x) rt t ht tx).mpr no
    exact empty ⟨_,valid,fun eq => ne (eq.symm.trans (replace_at _ _ _ _ _))⟩
  have on : Below H x.val P x.val r := by
    apply Classical.byContradiction
    intro off
    obtain ⟨X,seam,_⟩ := off_seam G r p x e rt inj solver aux off
    exact empty ⟨X,seam.1,fun eq => ne (eq.symm.trans seam.2.1)⟩
  have root : Free G r x r := ⟨t,ht,.root⟩
  have block : ¬ Free G r x z₀ :=
    fun h => empty (free_tail_produces_row G r x e (p x) ne h)
  have ms := below_trans H x.val P on (free_prefix G r p x root block mark).2
  obtain ⟨b,gb,fb,mb⟩ := solver aux s ms
  have hb := gray_valid H x.val gb
  have br := faithful_on_root H x.val fb on
  exact ⟨_,no_rows_gray G r p x e rt ne empty b gb,
    empty_faithful G r p x e b hb fb br,
    empty_marked G r p x e rt ne two root block s mark b hb fb mb ms⟩

end Knuth.Reference
#print axioms Knuth.Reference.only_aux

