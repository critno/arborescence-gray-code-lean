import MainLayer
set_option autoImplicit false
namespace Knuth
variable {V E : Type} (G : Digraph V E) (r : V) [DecidableEq V] [DecidableEq E]
local notation "Tree" => ParentMap G r
local notation "Head" => {y : V // y ≠ r}

variable {vs : List V} {n : Nat} {p : List E} {x : {y : V // y ≠ r}}
variable {e f : {d : E // G.head d = x.val}} {Q : List (ParentMap G r)} {Y q T : ParentMap G r}
variable {b : {y : V // y ≠ r}}
namespace CutFrame
variable (C : CutFrame G r vs n p x e f Q Y q T b)
include C
local notation "d" => C.rank G r
local notation "dT" => validDepth G r T (And.left (C.vt G r))


theorem projected_avoid {s : Nat} (an : C.Anchor G r s) (t : Tree) (v : Valid G r t)
    {z : V} (av : Avoid G r t x z) : C.pos G r s (graft t (C.main G r) T) z < d x.val := by
  let u := graft t (C.main G r) T
  have vu := C.original_state G r t v
  have lay := C.main_layer G r an u vu
  induction av with
  | root => rw [lay.root];exact C.positive G r x
  | step i ix _ ih =>
    by_cases hit : i ∈ C.main G r
    · have h := (C.in_main G r i).mp hit
      rw [C.pos_lo G r s u h]
      exact Nat.lt_of_le_of_ne h (fun e0 => ix (Subtype.ext (C.inj G r e0)))
    have same : u i = t i := by simp only [u,graft,if_neg hit]
    rw [← lay.flat i hit,same]
    exact ih

theorem third_upper {s : Nat} (an : C.Anchor G r s)
    (g : {g : E // G.head g = x.val}) (ge : g ≠ e) (gf : g ≠ f) :
    s < d x.val ∧ C.InU G r (G.tail g.val) := by
  classical
  have ng := C.split.last_forbids G r g ge gf
  have lay := C.main_layer G r an _ (C.vq G r)
  have bound : d x.val ≤ C.pos G r s q (G.tail g.val) := by
    apply Nat.le_of_not_gt
    intro lt
    exact ng (valid_replace_of_avoid G r _ x g lay.valid
      (lay.low_avoid (i := x) (by rw [C.pos_lo G r s q (Nat.le_refl _)];exact lt)))
  have pastX : d x.val < d (G.tail g.val) := by
    apply Nat.lt_of_not_ge
    intro le
    rw [C.pos_lo G r s q le] at bound
    exact (reduced_ne G r C.split.fail.reduced g.val).2
      (g.property.trans (C.inj G r (Nat.le_antisymm bound le)))
  obtain ⟨u,vu,hu⟩ := reduced_parent G r C.split.fail.reduced x g
  have av := C.projected_avoid G r an u vu (own_avoid G r u vu x)
  rw [hu] at av
  have lt : s < d x.val := by
    simp only [pos,if_neg (Nat.not_le_of_gt pastX)] at av
    split at av <;> omega
  refine ⟨lt,pastX,Nat.lt_of_not_ge ?_⟩
  intro ib
  rw [C.pos_b G r s q ib,if_neg (C.no_b G r (C.visible_q G r) ib)] at bound
  exact Nat.not_le_of_gt lt bound

theorem drop_upper {s : Nat} (an : C.Anchor G r s)
    {t : Tree} (vt : Valid G r t) (te : t x ≠ e) (tf : t x ≠ f) :
    C.Lower G r (graft t (C.main G r) T) := by
  classical
  have iu := (C.third_upper G r an (t x) te tf).2
  have n := C.projected_avoid G r an t vt (own_avoid G r t vt x)
  rcases C.partition G r (C.original_state G r t vt) with low|up
  · exact low
  rw [C.pos_u G r s _ iu,if_neg (C.no_u G r up iu)] at n
  exact False.elim (Nat.lt_irrefl _ n)

/-- No edge of the deletion graph skips a point in the forced initial
    interval. The estimate holds even for labels not on the current tree. -/
theorem entry_bound {s : Nat} (an : C.Anchor G r s) {t : Tree} (te : t x ≠ e)
    (i : Head) : min s (d i.val - 1) ≤ d (G.tail (t i).val) := by
  have sx := an.le
  by_cases eq : t i = T i
  · rw [eq]
    rcases Nat.lt_or_ge (d i.val) (d b.val) with hi|hi
    · rw [C.before G r hi];have := C.pred G r i;omega
    rcases an.atB i hi with ib|h
    · have := C.past G r (Or.inr ib)
      omega
    omega
  rcases Nat.lt_or_ge (d x.val) (d i.val) with hi|hi
  · rcases Nat.lt_or_ge (d i.val) (d b.val) with lt|ib
    · have := C.u_back G r (i := i) ⟨hi,lt⟩ _ eq;omega
    have post : d x.val < d (G.tail (t i).val) :=
      C.past G r ((C.b_back G r ib _ eq).imp_right And.left)
    omega
  by_cases ix : i = x
  · subst i
    have h := (C.third_upper G r an _ te (fun q0 => eq (q0.trans (C.vt G r).2.symm))).2.1
    omega
  rcases C.main_nondefault G r an hi ix _ eq with ⟨h,_⟩|⟨_,h⟩ <;> omega

theorem deletion_prefix {s : Nat} (an : C.Anchor G r s) {t : Tree}
    (vt : Valid G r t) (te : t x ≠ e) {i : Head} (lo : d i.val ≤ s) : t i = T i := by
  have h : ∀ v, Avoid G r t i v → d v < d i.val := by
    intro v av
    induction av with
    | root => rw [C.root G r];exact C.positive G r i
    | step j ji _ ih =>
      have neq : d j.val ≠ d i.val := fun h => ji (Subtype.ext (C.inj G r h))
      have := C.entry_bound G r an te j
      omega
  have lt := h _ (own_avoid G r t vt i)
  apply Classical.byContradiction
  intro ne
  by_cases ix : i = x
  · subst i
    have := (C.third_upper G r an _ te (fun h => ne (h.trans (C.vt G r).2.symm))).2.1
    omega
  rcases C.main_nondefault G r an (Nat.le_trans lo an.le) ix _ ne with ⟨u,_⟩|⟨_,u⟩
  · omega
  · have := an.le;omega

end CutFrame
end Knuth
#print axioms Knuth.CutFrame.third_upper
#print axioms Knuth.CutFrame.deletion_prefix

