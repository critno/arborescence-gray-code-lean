import Heavy
set_option autoImplicit false
namespace Knuth
variable {V E : Type} (G : Digraph V E) (r : V) [DecidableEq V] [DecidableEq E]
local notation "Tree" => ParentMap G r
local notation "Head" => {y : V // y ≠ r}


structure CutFrame (vs : List V) (n : Nat) (p : List E) (x : Head)
    (e f : {d : E // G.head d = x.val}) (Q : List Tree) (Y q T : Tree) (b : Head) : Prop where
  split : FailureSplit G r vs n p x e f Q Y q
  span : IsSpanning G r p
  lock : Locked G r x f Y
  cut : RowCut G r x f T Y q
  turn : T b ≠ Y b
  early : ∀ i : Head, Below G r Y i.val b.val → i ≠ b → T i = Y i

variable {vs : List V} {n : Nat} {p : List E} {x : {y : V // y ≠ r}}
variable {e f : {d : E // G.head d = x.val}} {Q : List (ParentMap G r)} {Y q T : ParentMap G r}
variable {b : {y : V // y ≠ r}}



theorem heavy_frame (B : FailureSplit G r vs n p x e f Q Y q)
    (sp : IsSpanning G r p) (heavy : Heavy G r Y x) :
    ∃ T b, CutFrame G r vs n p x e f Q Y q T b := by
  have lock := B.heavy_locked G r sp heavy
  obtain ⟨T,cut⟩ := B.heavy_cut G r sp heavy
  obtain ⟨k,ne⟩ := cut_different_coordinate G r cut.2.2.1
  let d := validDepth G r Y (B.valid_first G r)
  let P := fun m => ∃ h : Head, Y h ≠ T h ∧ d h.val = m
  obtain ⟨_,⟨b,bn,rfl⟩,least⟩ := least_nat_witness P (d k.val) ⟨k,ne,rfl⟩
  refine ⟨T,b,B,sp,lock,cut,Ne.symm bn,?_⟩
  intro i ib ne
  apply Classical.byContradiction
  intro h
  have lim := least _ ⟨i,Ne.symm h,rfl⟩
  have eq := descendant_depth_eq G r Y (B.valid_first G r) ib
  exact ne (Subtype.ext (eq.2 (Nat.le_antisymm eq.1 lim)))

namespace CutFrame
variable (C : CutFrame G r vs n p x e f Q Y q T b)
include C
omit [DecidableEq E] in
theorem vy : Fibre G r x f Y := ⟨C.split.valid_first G r,C.split.first⟩
omit [DecidableEq E] in
theorem vq : Fibre G r x f q := ⟨C.split.valid_last G r,C.split.last⟩
omit [DecidableEq E] in
theorem vt : Fibre G r x f T := ⟨C.cut.1,C.cut.2.1⟩

noncomputable def rank : V → Nat := validDepth G r Y (C.vy G r).1
omit [DecidableEq E] in
theorem root : C.rank G r r = 0 :=
  depth_unique G r Y (validDepth_depth G r Y (C.vy G r).1 r) .root
omit [DecidableEq E] in
theorem pred (i : Head) : C.rank G r (G.tail (Y i).val) + 1 = C.rank G r i.val :=
  validDepth_pred G r Y (C.vy G r).1 i
omit [DecidableEq E] in
theorem positive (i : Head) : 0 < C.rank G r i.val := by
  rw [← C.pred G r i];exact Nat.succ_pos _

theorem ord (v w : V) : Below G r Y v w ↔ C.rank G r v ≤ C.rank G r w := by
  have vy' := (C.vy G r).1
  refine ⟨fun h => (descendant_depth_eq G r Y vy' h).1,?_⟩
  intro le
  obtain ⟨m,te⟩ := C.split.terminal_is_head G r
  have top : ∀ z, Below G r Y z m.val := by
    intro z
    by_cases e0 : z = r
    · subst z;exact selected_below G r Y te.1 C.split.path
    exact path_heads_above G r Y te.1 C.split.path ⟨z,e0⟩ (C.span _)
  rcases ancestors_compare G r Y (top v) (top w) with h|h
  · exact h
  have t := descendant_depth_eq G r Y vy' h
  have eq := t.2 (Nat.le_antisymm t.1 le)
  rw [eq];exact .refl

theorem inj {v w : V} (e0 : C.rank G r v = C.rank G r w) : v = w :=
  below_antisymm G r Y (C.vy G r).1 ((C.ord G r v w).mpr (Nat.le_of_eq e0))
    ((C.ord G r w v).mpr (Nat.le_of_eq e0.symm))

theorem fixed {u : Tree} (vu : Fibre G r x f u) {i : Head}
    (low : C.rank G r i.val ≤ C.rank G r x.val) : u i = Y i :=
  C.lock u vu i ((C.ord G r _ _).mpr low)

theorem xb : C.rank G r x.val < C.rank G r b.val :=
  Nat.lt_of_not_ge (fun ge => C.turn (C.fixed G r (C.vt G r) ge))

theorem before {i : Head} (lo : C.rank G r i.val < C.rank G r b.val) : T i = Y i :=
  C.early i ((C.ord G r _ _).mpr (Nat.le_of_lt lo)) (fun eq => by subst i;omega)

theorem prefix_below {i j : Head} (hi : C.rank G r i.val ≤ C.rank G r j.val)
    (hj : C.rank G r j.val < C.rank G r b.val) : Below G r T i.val j.val := by
  obtain ⟨l,w,sel,_⟩ := selected_root_path G r Y (C.vy G r).1 j.val
  have keep := selected_by_agreement G r (b := T) sel (fun z m =>
    C.before G r (Nat.lt_of_le_of_lt ((C.ord G r _ _).mp (path_heads_above G r Y w sel z m)) hj))
  exact path_heads_above G r T w keep i
    (on_selected_walk G r Y i w sel ((C.ord G r _ _).mpr hi))

theorem lower_limit {u : Tree} (vu : Fibre G r x f u)
    (no : ¬RowBypass G r x f T Y u) (i : Head) (ne : T i ≠ u i) :
    C.rank G r x.val < C.rank G r i.val ∧ C.rank G r i.val < C.rank G r b.val := by
  refine ⟨Nat.lt_of_not_ge (fun ge => ne ((C.fixed G r (C.vt G r) ge).trans
    (C.fixed G r vu ge).symm)),Nat.lt_of_not_ge ?_⟩
  intro ge
  have ac : Across G r x f T Y u := ⟨C.vt G r,C.vy G r,vu,no⟩
  exact C.turn (ac.back_agree G r vs C.split.fail.nd C.split.fail.cover i ne b ((C.ord G r _ _).mpr ge))

theorem mid_head : ∃ i : Head, T i ≠ q i ∧
    C.rank G r x.val < C.rank G r i.val ∧ C.rank G r i.val < C.rank G r b.val := by
  obtain ⟨i,ne⟩ := cut_different_coordinate G r C.cut.2.2.2.1
  exact ⟨i,ne,C.lower_limit G r (C.vq G r) C.cut.2.2.2.2 i ne⟩

theorem upper_limit {u : Tree} (vu : Fibre G r x f u)
    (path : RowBypass G r x f T Y u) (i : Head) (ne : T i ≠ u i) :
    C.rank G r b.val ≤ C.rank G r i.val := by
  apply Nat.le_of_not_gt
  intro lt
  obtain ⟨j,nj,_,lj⟩ := C.mid_head G r
  have ac : Across G r x f T u q := ⟨C.vt G r,vu,C.vq G r,fun h =>
    C.cut.2.2.2.2 (bypass_trans G r path h)⟩
  rcases Nat.le_total (C.rank G r i.val) (C.rank G r j.val) with le|le
  · exact ne (ac.agree_to G r vs C.split.fail.nd C.split.fail.cover j nj i (C.prefix_below G r le lj))
  · exact nj ((ac.symm G r).agree_to G r vs C.split.fail.nd C.split.fail.cover i ne j
      (C.prefix_below G r le lt))

end CutFrame
end Knuth
#print axioms Knuth.heavy_frame
#print axioms Knuth.CutFrame.upper_limit

