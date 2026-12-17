import FibreTriangle
set_option autoImplicit false
namespace Knuth
variable {V E : Type} (G : Digraph V E) (r : V) [DecidableEq V] [DecidableEq E]
local notation "Tree" => ParentMap G r
local notation "Head" => {y : V // y ≠ r}


/-- Opposite sides of a fixed-parent cut. Equality U=T is allowed. -/
structure Across (x : Head) (f : {d : E // G.head d = x.val}) (T U W : Tree) : Prop where
  vt : Fibre G r x f T
  vu : Fibre G r x f U
  vw : Fibre G r x f W
  sep : ¬RowBypass G r x f T U W

namespace Across
variable {x : {y : V // y ≠ r}} {f : {d : E // G.head d = x.val}}
variable {T U W : ParentMap G r}
variable (A : Across G r x f T U W)
include A

omit [DecidableEq E] in
theorem symm : Across G r x f T W U :=
  ⟨A.vt,A.vw,A.vu,fun h => A.sep (bypass_symm G r h)⟩

variable (vs : List V) (nd : vs.Nodup) (cov : ∀ y, y ∈ vs)
include nd cov
theorem incompatible (i j : Head) (ui : T i ≠ U i) (wj : T j ≠ W j)
    (z : Tree) (v : Fibre G r x f z) (zi : z i ≠ T i) (zj : z j ≠ T j) : False :=
  A.sep (bypass_trans G r
    (bypass_shared G r vs nd cov x f T U z A.vu.1 v.1 A.vu.2 v.2 i (Ne.symm ui) zi)
    (bypass_shared G r vs nd cov x f T z W v.1 A.vw.1 v.2 A.vw.2 j zj (Ne.symm wj)))

/-- A direct change toward U can only enter from below every W-change.
    The proof uses an explicit common neighbour in the frozen fibre. -/
theorem direct (i h : Head) (ui : T i ≠ U i) (wh : T h ≠ W h)
    (safe : Avoid G r T i (G.tail (U i).val)) :
    Below G r T h.val (G.tail (U i).val) := by
  obtain ⟨j,hj,aj,wj⟩ := first_entry_below G r T W A.vt.1 h wh
    ((valid_iff_reach G r W).mp A.vw.1 h.val) .refl
  have ij : i ≠ j := by
    intro e
    subst j
    exact A.sep (bypass_shared G r vs nd cov x f T U W A.vu.1 A.vw.1 A.vu.2 A.vw.2
      i (Ne.symm ui) (Ne.symm wj))
  have ix : x ≠ i := by intro e;subst i;exact ui (A.vt.2.trans A.vu.2.symm)
  have jx : x ≠ j := by intro e;subst j;exact wj (A.vt.2.trans A.vw.2.symm)
  rcases reach_avoid_or_below G r T h ((valid_iff_reach G r T).mp A.vt.1 (G.tail (U i).val))
    with avoid | below
  · have alt := avoidance_below G r T A.vt.1 h j hj aj
    let z := replace G r (replace G r T i (U i)) j (W j)
    have vz : Valid G r z := valid_replace_of_avoid G r _ j (W j)
      (valid_replace_of_avoid G r T i (U i) A.vt.1 safe)
      (preserve_other_avoid G r T j i (Ne.symm ij) (U i)
        (avoidance_below G r T A.vt.1 h j hj avoid) safe alt)
    have zf : z x = f := by simp only [z,replace_away G r _ _ _ _ jx,replace_away G r _ _ _ _ ix,A.vt.2]
    exact (A.incompatible G r vs nd cov i j ui wj z ⟨vz,zf⟩
      (by simpa only [z,replace_away G r _ _ _ _ ij,replace_at] using Ne.symm ui)
      (by simpa only [z,replace_at] using Ne.symm wj)).elim
  exact below

theorem agree_to (h : Head) (wh : T h ≠ W h) (i : Head) (ih : Below G r T i.val h.val) :
    T i = U i := by
  apply Classical.byContradiction
  intro ui
  obtain ⟨j,ij,aj,uj⟩ := first_entry_below G r T U A.vt.1 i ui
    ((valid_iff_reach G r U).mp A.vu.1 i.val) .refl
  have toward := A.direct G r vs nd cov j h uj wh (avoidance_below G r T A.vt.1 i j ij aj)
  exact avoid_below_absurd G r T i (below_trans G r T ih toward) aj

/-- Cutting away a triangle at h freezes the *entire* T-path to h on
    the other side. No explicit contraction of forced arcs is required. -/
theorem preserved (h : Head) (wh : T h ≠ W h)
    {l : List E} (p : Walk G r h.val l) (sel : Extends G r T l) :
    Extends G r U l :=
  selected_by_agreement G r sel (fun i m =>
    (A.agree_to G r vs nd cov h wh i (path_heads_above G r T p sel i m)).symm)

theorem back_agree (h : Head) (wh : T h ≠ W h) (i : Head) (ih : Below G r U i.val h.val) :
    T i = U i := by
  obtain ⟨l,p,sel,_⟩ := selected_root_path G r T A.vt.1 h.val
  have keep := A.preserved G r vs nd cov h wh p sel
  exact selected_agrees G r sel keep i (on_selected_walk G r U i p keep ih)

end Across

variable {vs : List V} {n : Nat} {p : List E} {x : {y : V // y ≠ r}}
variable {e f : {d : E // G.head d = x.val}} {Q : List (ParentMap G r)} {Y q : ParentMap G r}
namespace FailureSplit
variable (B : FailureSplit G r vs n p x e f Q Y q)
include B

/-- The triangle argument needs no choice of a common earliest odd block.
    Each seam is separated independently; all resulting gates fix the
    same path prescribed by Y, through the high-degree head h. -/
theorem triangle_agreement (h : Head) (hx : h ≠ x) (rich : Rich G r h)
    (use : TailUsable G r x f h) (X : Tree) (s : Seam G r x e f X)
    (i : Head) (ih : Below G r Y i.val h.val) : X i = Y i := by
  obtain ⟨T,w,vt,vw,wh,sy,sx⟩ := B.blocked_triangle G r h hx rich use X s
  have ay : Across G r x f T Y w := ⟨vt,⟨B.valid_first G r,B.first⟩,vw,sy⟩
  have ax : Across G r x f T X w := ⟨vt,⟨s.1,s.2.1⟩,vw,sx⟩
  obtain ⟨l,t,sel,_⟩ := selected_root_path G r T vt.1 h.val
  have y := ay.preserved G r vs B.fail.nd B.fail.cover h wh t sel
  have x' := ax.preserved G r vs B.fail.nd B.fail.cover h wh t sel
  exact selected_agrees G r x' y i (on_selected_walk G r Y i t y ih)

end FailureSplit
end Knuth
#print axioms Knuth.FailureSplit.triangle_agreement

