import CutFrame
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

/-- U = earlier movable coordinates, B = later coordinates along Y.
    The directions inside B are measured in T, not in Y. -/
def InU (v : V) : Prop := d x.val < d v ∧ d v < d b.val
def InB (v : V) : Prop := d b.val ≤ d v

def Lower (u : Tree) : Prop := ∀ i, T i ≠ u i → C.InU G r i.val
def Upper (u : Tree) : Prop := ∀ i, T i ≠ u i → C.InB G r i.val

theorem partition {u : Tree} (vu : Fibre G r x f u) : C.Lower G r u ∨ C.Upper G r u := by
  by_cases h : RowBypass G r x f T Y u
  · exact Or.inr (C.upper_limit G r vu h)
  · exact Or.inl (C.lower_limit G r vu h)

theorem visible_Y : C.Upper G r Y := by
  intro i ne
  exact Nat.le_of_not_gt (fun lo => ne (C.before G r lo))
theorem visible_q : C.Lower G r q := C.lower_limit G r (C.vq G r) C.cut.2.2.2.2

theorem past {v : V} (h : C.InU G r v ∨ C.InB G r v) : d x.val < d v :=
  h.elim And.left (fun e => Nat.lt_of_lt_of_le (C.xb G r) e)

theorem use {i : Head} (h : C.InU G r i.val ∨ C.InB G r i.val) : TailUsable G r x f i :=
  C.split.late_usable G r i (fun e => Nat.not_le_of_gt (C.past G r h) ((C.ord G r _ _).mp e))

theorem active {i : Head} (hi : C.InU G r i.val ∨ C.InB G r i.val) :
    ∃ u, Fibre G r x f u ∧ T i ≠ u i := by
  obtain ⟨w,vw,ne⟩ := C.split.fail.reduced.mobile i (T i)
  obtain ⟨u,vu,eq⟩ := C.use G r hi (w i)
  exact ⟨u,vu,fun e0 => ne (eq.symm.trans e0.symm)⟩

theorem upper_side {u : Tree} (vu : Fibre G r x f u)
    {i : Head} (hi : C.InB G r i.val) (ne : T i ≠ u i) : RowBypass G r x f T Y u :=
  Classical.byContradiction (fun no => Nat.not_le_of_gt (C.lower_limit G r vu no i ne).2 hi)

theorem lower_side {u : Tree} (vu : Fibre G r x f u)
    {i : Head} (hi : C.InU G r i.val) (ne : T i ≠ u i) : ¬RowBypass G r x f T Y u :=
  fun path => Nat.not_le_of_gt hi.2 (C.upper_limit G r vu path i ne)

theorem separated {u v : Tree} (vu : Fibre G r x f u) (vv : Fibre G r x f v)
    {i j : Head} (hi : C.InU G r i.val) (hj : C.InB G r j.val)
    (ui : T i ≠ u i) (vj : T j ≠ v j) : Across G r x f T u v :=
  ⟨C.vt G r,vu,vv,fun path => C.lower_side G r vu hi ui
    (bypass_trans G r (C.upper_side G r vv hj vj) (bypass_symm G r path))⟩

theorem apart {i j : Head} (hi : C.InU G r i.val) (hj : C.InB G r j.val) :
    ¬Below G r T i.val j.val ∧ ¬Below G r T j.val i.val := by
  obtain ⟨u,vu,ui⟩ := C.active G r (Or.inl hi)
  obtain ⟨v,vv,vj⟩ := C.active G r (Or.inr hj)
  have ac := C.separated G r vu vv hi hj ui vj
  exact ⟨fun h => ui (ac.agree_to G r vs C.split.fail.nd C.split.fail.cover j vj i h),
    fun h => vj ((ac.symm G r).agree_to G r vs C.split.fail.nd C.split.fail.cover i ui j h)⟩

theorem below_before {u v : V} (hv : d v < d b.val) :
    Below G r T u v ↔ d u ≤ d v := by
  by_cases hr : u = r
  · subst u
    have reach := (valid_iff_reach G r T).mp (C.vt G r).1 v
    have bl : Below G r T r v := by
      induction reach with
      | root => exact .refl
      | step k _ ih => exact .step k (ih (by
          have h : d k.val < d b.val := hv
          have eq := C.before G r h
          rw [eq];have := C.pred G r k;omega))
    exact iff_of_true bl (by rw [C.root G r];omega)
  by_cases vr : v = r
  · subst v
    exact iff_of_false (fun h => avoid_below_absurd G r T ⟨u,hr⟩ h .root)
      (by rw [C.root G r];exact Nat.not_le_of_gt (C.positive G r ⟨u,hr⟩))
  obtain ⟨l,w,sel,_⟩ := selected_root_path G r Y (C.vy G r).1 v
  have keep := selected_by_agreement G r (b := T) sel (fun i m =>
    C.before G r (Nat.lt_of_le_of_lt ((C.ord G r _ _).mp (path_heads_above G r Y w sel i m)) hv))
  rw [← C.ord G r]
  exact ⟨fun h => path_heads_above G r Y w sel ⟨u,hr⟩ (on_selected_walk G r T ⟨u,hr⟩ w keep h),
    fun h => path_heads_above G r T w keep ⟨u,hr⟩ (on_selected_walk G r Y ⟨u,hr⟩ w sel h)⟩

theorem rank_before {v : V} (hv : d v < d b.val) : dT v = d v := by
  have reach := (valid_iff_reach G r Y).mp (C.vy G r).1 v
  induction reach with
  | root => rw [C.root G r];exact depth_unique G r T (validDepth_depth G r T (C.vt G r).1 r) .root
  | step k _ ih =>
    have t := validDepth_pred G r T (C.vt G r).1 k
    rw [C.before G r hv] at t
    have h := C.pred G r k
    rw [ih (by omega)] at t
    exact t.symm.trans h

theorem u_tip : C.InU G r (G.tail (Y b).val) := by
  obtain ⟨i,_,lo,hi⟩ := C.mid_head G r
  have := C.pred G r b
  unfold InU
  omega

theorem different {i : Head} (h : C.InU G r i.val ∨ C.InB G r i.val) : i ≠ x := by
  intro eq
  subst i
  exact Nat.lt_irrefl _ (C.past G r h)

theorem direct_u {i : Head} (iu : C.InU G r i.val)
    (g : {e : E // G.head e = i.val}) (ne : T i ≠ g)
    (safe : Avoid G r T i (G.tail g.val))
    {j : Head} (jb : C.InB G r j.val) : Below G r T j.val (G.tail g.val) := by
  obtain ⟨u,vu,ui⟩ := C.use G r (Or.inl iu) g
  obtain ⟨v,vv,vj⟩ := C.active G r (Or.inr jb)
  have ac := C.separated G r vu vv iu jb (fun eq => ne (eq.trans ui)) vj
  rw [← ui] at safe ⊢
  exact ac.direct G r vs C.split.fail.nd C.split.fail.cover i j (fun eq => ne (eq.trans ui)) vj safe

theorem direct_b {i : Head} (ib : C.InB G r i.val)
    (g : {e : E // G.head e = i.val}) (ne : T i ≠ g)
    (safe : Avoid G r T i (G.tail g.val))
    {j : Head} (ju : C.InU G r j.val) : Below G r T j.val (G.tail g.val) := by
  obtain ⟨u,vu,ui⟩ := C.use G r (Or.inr ib) g
  obtain ⟨v,vv,vj⟩ := C.active G r (Or.inl ju)
  have ac := (C.separated G r vv vu ju ib vj (fun eq => ne (eq.trans ui))).symm G r
  rw [← ui] at safe ⊢
  exact ac.direct G r vs C.split.fail.nd C.split.fail.cover i j (fun eq => ne (eq.trans ui)) vj safe

theorem b_tip : ∃ z : Head, C.InB G r z.val ∧
    ∀ i : Head, C.InB G r i.val → Below G r T i.val z.val := by
  obtain ⟨i,ni,li,hi⟩ := C.mid_head G r
  obtain ⟨k,ik,avoid,nk⟩ := first_entry_below G r T q (C.vt G r).1 i ni
    ((valid_iff_reach G r q).mp (C.vq G r).1 i.val) .refl
  have ku := C.visible_q G r k nk
  have all : ∀ j : Head, C.InB G r j.val → Below G r T j.val (G.tail (q k).val) :=
    fun _ jb => C.direct_u G r ku _ nk (avoidance_below G r T (C.vt G r).1 i k ik avoid) jb
  have ib : C.InB G r (G.tail (q k).val) := by
    apply Nat.le_of_not_gt
    intro lt
    exact Nat.not_le_of_gt lt ((C.below_before G r lt).mp (all b (Nat.le_refl _)))
  have nr : G.tail (q k).val ≠ r := by
    intro eq;rw [eq] at ib
    exact Nat.not_le_of_gt (C.positive G r b) (by simpa only [C.root G r] using (show d b.val ≤ d r from ib))
  exact ⟨⟨_,nr⟩,ib,all⟩

end CutFrame
end Knuth
#print axioms Knuth.CutFrame.b_tip

