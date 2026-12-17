import ReachProfile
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

noncomputable def coord (l h : Nat) : List Head :=
  (spine G r p).filter fun i => decide (l < d i.val ∧ d i.val ≤ h)

omit [DecidableEq E] in
theorem mem_coord (l h : Nat) (i : Head) :
    i ∈ C.coord G r l h ↔ l < d i.val ∧ d i.val ≤ h := by
  rw [coord,List.mem_filter,spine_mem]
  exact ⟨fun m => of_decide_eq_true m.2,fun e0 => ⟨C.span i,decide_eq_true e0⟩⟩

theorem coord_sorted (l h : Nat) :
    (C.coord G r l h).Pairwise (fun i j => d i.val < d j.val) := by
  obtain ⟨m,te⟩ := C.split.terminal_is_head G r
  exact List.Pairwise.filter _ (spine_sorted G r Y (C.vy G r).1 te.1 C.split.path).1

omit [DecidableEq E] in
theorem occurrence {v : V} {k : Nat} (pos : 0 < k) (le : k ≤ d v) :
    ∃ i : Head, d i.val = k := by
  have h := (valid_iff_reach G r Y).mp (C.vy G r).1 v
  induction h with
  | root => rw [C.root G r] at le;omega
  | step i h ih =>
    by_cases eq : d i.val = k
    · exact ⟨i,eq⟩
    have := C.pred G r i
    exact ih (by omega)

noncomputable def main : List Head := C.coord G r 0 (d x.val)
omit [DecidableEq E] in
theorem in_main (i : Head) : i ∈ C.main G r ↔ d i.val ≤ d x.val :=
  (C.mem_coord G r 0 _ i).trans (and_iff_right (C.positive G r i))

theorem main_layer {s : Nat} (an : C.Anchor G r s) (u : Tree) (vu : Fibre G r x f u) :
    Layer G r u (C.main G r) (C.pos G r s u) := by
  have eq : ∀ i ∈ C.main G r, C.pos G r s u i.val = d i.val :=
    fun i m => C.pos_lo G r s u ((C.in_main G r i).mp m)
  refine ⟨vu.1,?_,?_,?_,?_⟩
  · rw [C.pos_lo G r s u (v := r) (by rw [C.root G r];omega),C.root G r]
  · intro i im j jm e0
    rw [eq i im,eq j jm] at e0
    exact Subtype.ext (C.inj G r e0)
  · intro i im
    have h := (C.in_main G r i).mp im
    have t := C.pred G r i
    have h' : d (G.tail (Y i).val) ≤ d x.val := by omega
    rw [C.fixed G r vu h,eq i im,C.pos_lo G r s u h']
    exact t
  · intro i off
    by_cases ib : C.InB G r i.val
    · exact C.equal_b G r an u vu ib
    exact C.equal_u G r s u vu
      ⟨Nat.lt_of_not_ge (fun h => off ((C.in_main G r i).mpr h)),Nat.lt_of_not_ge ib⟩

theorem main_back {s : Nat} (an : C.Anchor G r s)
    {u : Tree} (vu : Fibre G r x f u) {i : Head} (im : i ∈ C.main G r)
    (g : {g : E // G.head g = i.val}) (ne : g ≠ u i) (ix : i ≠ x) :
    d i.val ≤ C.pos G r s u (G.tail g.val) := by
  have hi := (C.in_main G r i).mp im
  apply Nat.le_of_not_gt
  intro lt
  have li := C.main_layer G r an _ vu
  have safe := li.low_avoid (i := i) (v := G.tail g.val) (by rw [C.pos_lo G r s u hi];exact lt)
  have vg := valid_replace_of_avoid G r _ i g vu.1 safe
  have rfx : Fibre G r x f (replace G r u i g) :=
    ⟨vg,(replace_away G r u i g x (Ne.symm ix)).trans vu.2⟩
  exact ne ((replace_at G r u i g).symm.trans ((C.fixed G r rfx hi).trans (C.fixed G r vu hi).symm))

theorem minimum_position (s : Nat) : ∃ u, Fibre G r x f u ∧
    ∀ v, d x.val < d v → C.pos G r s u v = s := by
  classical
  obtain ⟨i,_,hi,lt⟩ := C.mid_head G r
  obtain ⟨j,eq⟩ := C.occurrence G r (Nat.succ_pos (d x.val)) (v := i.val) hi
  have ju : C.InU G r j.val := ⟨by omega,by omega⟩
  obtain ⟨u,vu,uj⟩ := C.active G r (Or.inl ju)
  have low : C.Lower G r u := C.lower_limit G r vu (C.lower_side G r vu ju uj)
  refine ⟨u,vu,?_⟩
  intro v lv
  by_cases ib : C.InB G r v
  · rw [C.pos_b G r s u ib,if_neg (C.no_b G r low ib)]
  have uv : C.InU G r v := ⟨lv,Nat.lt_of_not_ge ib⟩
  have ch : Changed G r T u v := ⟨j,Ne.symm uj,(C.below_before G r uv.2).mpr (by omega)⟩
  rw [C.pos_u G r s u uv,if_pos ch]

theorem main_nondefault {s : Nat} (an : C.Anchor G r s)
    {i : Head} (hi : d i.val ≤ d x.val) (ix : i ≠ x)
    (g : {g : E // G.head g = i.val}) (ne : g ≠ T i) :
    (d i.val ≤ d (G.tail g.val) ∧ d (G.tail g.val) ≤ d x.val) ∨
      (d i.val ≤ s ∧ d x.val < d (G.tail g.val)) := by
  obtain ⟨u,vu,low⟩ := C.minimum_position G r s
  have diff : g ≠ u i := fun e0 => ne (e0.trans ((C.fixed G r vu hi).trans (C.fixed G r (C.vt G r) hi).symm))
  have h := C.main_back G r an vu ((C.in_main G r i).mpr hi) g diff ix
  rcases Nat.lt_or_ge (d x.val) (d (G.tail g.val)) with lt|le
  · exact Or.inr ⟨by rw [low _ lt] at h;exact h,lt⟩
  exact Or.inl ⟨by rw [C.pos_lo G r s u le] at h;exact h,le⟩

theorem original_state (t : Tree) (v : Valid G r t) :
    Fibre G r x f (graft t (C.main G r) T) := by
  obtain ⟨l,wl,sel,_⟩ := selected_root_path G r Y (C.vy G r).1 x.val
  have eq : graft t (C.main G r) T = pathOverlay G r l Y t := by
    funext i
    have iff' : i ∈ C.main G r ↔ i.val ∈ l.map G.head :=
      (C.in_main G r i).trans ((C.ord G r _ _).symm.trans
        ⟨on_selected_walk G r Y i wl sel,path_heads_above G r Y wl sel i⟩)
    by_cases hi : i ∈ C.main G r
    · simp only [graft,pathOverlay,if_pos hi,if_pos (iff'.mp hi),
        C.fixed G r (C.vt G r) ((C.in_main G r i).mp hi)]
    · simp only [graft,pathOverlay,if_neg hi,if_neg (fun m => hi (iff'.mpr m))]
  refine ⟨by rw [eq];exact overlay_valid G r wl Y t (C.vy G r).1 v sel,?_⟩
  have xm := (C.in_main G r x).mpr (Nat.le_refl _)
  simp only [graft,if_pos xm,(C.vt G r).2]

end CutFrame
end Knuth
#print axioms Knuth.CutFrame.main_nondefault
#print axioms Knuth.CutFrame.original_state

