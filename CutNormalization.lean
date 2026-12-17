import CutArms
set_option autoImplicit false
namespace Knuth
universe u v
variable {V : Type u} {E : Type v} (G : Digraph V E) (r : V) [DecidableEq V]
local notation "Head" => {x : V // x ≠ r}
local notation "Tree" => ParentMap G r

def ChangesOn (a b : Tree) (x : Head) : Prop :=
  ∃ t : Tree, CutConnected G r b t a ∧ a x ≠ t x

theorem cut_connected_refl (a b : Tree) (hb : Valid G r b) (hne : b ≠ a) :
    CutConnected G r b b a :=
  ⟨[b],rfl,rfl,trivial,fun t ht => by
    have eq := List.mem_singleton.mp ht
    subst t
    exact ⟨hb,hne⟩⟩

omit [DecidableEq V] in
theorem cut_different_coordinate {a b : Tree} (h : b ≠ a) : ∃ x : Head, a x ≠ b x := by
  classical
  apply Classical.byContradiction
  intro n
  apply h
  funext x
  apply Classical.byContradiction
  intro s
  exact n ⟨x, Ne.symm s⟩

theorem separated_if_changes_on_opposites (a b c : Tree)
    (sep : ¬CutConnected G r b c a) {s t : Tree}
    (bs : CutConnected G r b s a) (ct : CutConnected G r c t a) :
    ¬CutConnected G r s t a := fun h =>
  sep (cutConnected_trans G r bs (cutConnected_trans G r h (cutConnected_symm G r ct)))

theorem cut_connected_last_valid {a b c : Tree} (h : CutConnected G r b c a) :
    Valid G r c ∧ c ≠ a := by
  obtain ⟨l,_,hl,_,hm⟩ := h
  obtain ⟨q,eq⟩ := List.getLast?_eq_some_iff.mp hl
  exact hm c (eq.symm ▸ List.mem_append_right q (List.mem_singleton.mpr rfl))

theorem two_cut_components (a b c : Tree)
    (ha : Valid G r a) (hb : Valid G r b) (hc : Valid G r c)
    (nb : b ≠ a) (nc : c ≠ a) (sep : ¬CutConnected G r b c a)
    (coords : List Head) (hn : coords.Nodup) (hall : ∀ x, x ∈ coords)
    (t : Tree) (ht : Valid G r t) (nt : t ≠ a) :
    CutConnected G r b t a ∨ CutConnected G r c t a := by
  classical
  apply Classical.byContradiction
  intro n
  obtain ⟨i,hi⟩ := cut_different_coordinate G r nb
  obtain ⟨j,hj⟩ := cut_different_coordinate G r nc
  obtain ⟨k,hk⟩ := cut_different_coordinate G r nt
  exact no_three_components_changing_heads G r a b c t ha hb hc ht i j k hi hj hk coords hn hall
    sep (fun p => n (Or.inl p)) (fun p => n (Or.inr p))

theorem changes_on_incomparable (a b c : Tree) (ha : Valid G r a)
    (sep : ¬CutConnected G r b c a)
    (coords : List Head) (hn : coords.Nodup) (hall : ∀ x, x ∈ coords)
    {x y : Head} (hx : ChangesOn G r a b x) (hy : ChangesOn G r a c y) :
    ¬Below G r a x.val y.val ∧ ¬Below G r a y.val x.val := by
  obtain ⟨s,bs,sx⟩ := hx
  obtain ⟨t,ct,ty⟩ := hy
  exact separated_head_incomparable G r a s t ha
    (cut_connected_last_valid G r bs).1 (cut_connected_last_valid G r ct).1 x y sx ty coords hn hall
    (separated_if_changes_on_opposites G r a b c sep bs ct)

theorem changes_on_direct_terminal_bound (a b c : Tree) (ha : Valid G r a)
    (sep : ¬CutConnected G r b c a)
    (coords : List Head) (hn : coords.Nodup) (hall : ∀ x, x ∈ coords)
    (y : Head) (f : {e : E // G.head e = y.val}) (ne : a y ≠ f)
    (cy : CutConnected G r c (replace G r a y f) a)
    {x : Head} (hx : ChangesOn G r a b x) :
    Below G r a x.val (G.tail f.val) := by
  obtain ⟨t,bt,tx⟩ := hx
  exact localized_opposite_tail G r a t ha (cut_connected_last_valid G r bt).1 x y tx f ne
    (cut_connected_last_valid G r cy).1 coords hn hall
    (separated_if_changes_on_opposites G r a b c sep bt cy)

theorem active_head_partition (a b c : Tree) (ha : Valid G r a)
    (hb : Valid G r b) (hc : Valid G r c)
    (nb : b ≠ a) (nc : c ≠ a) (sep : ¬CutConnected G r b c a)
    (coords : List Head) (hn : coords.Nodup) (hall : ∀ x, x ∈ coords)
    (x : Head) (active : ∃ t : Tree, Valid G r t ∧ a x ≠ t x) :
    (ChangesOn G r a b x ∨ ChangesOn G r a c x) ∧
    ¬(ChangesOn G r a b x ∧ ChangesOn G r a c x) := by
  obtain ⟨t,ht,tx⟩ := active
  refine ⟨?_,?_⟩
  · rcases two_cut_components G r a b c ha hb hc nb nc sep coords hn hall t ht
      (fun h => tx (h ▸ rfl)) with bt | ct
    · exact Or.inl ⟨t,bt,tx⟩
    · exact Or.inr ⟨t,ct,tx⟩
  · intro h
    exact (changes_on_incomparable G r a b c ha sep coords hn hall h.1 h.2).1 .refl

omit [DecidableEq V] in
theorem below_nonroot (a : Tree) {x z : V} (nx : x ≠ r)
    (p : Below G r a x z) : z ≠ r := by
  cases p with
  | refl => exact nx
  | step k _ => exact k.property

theorem cut_find_direct_move (a c : Tree) (ha : Valid G r a)
    (hc : Valid G r c) (nc : c ≠ a)
    (coords : List Head) (hn : coords.Nodup) (hall : ∀ x, x ∈ coords) :
    ∃ y : Head, a y ≠ c y ∧ CutConnected G r c (replace G r a y (c y)) a := by
  obtain ⟨i,hi⟩ := cut_different_coordinate G r nc
  obtain ⟨k,_,_,h,l,h₁,h₂,h₃,hm⟩ := first_entry_localization G r a c ha hc i hi coords hn hall
  refine ⟨k,?_,cutConnected_symm G r ⟨l,h₁,h₂,h₃,fun t ht => ⟨(hm t ht).1,(hm t ht).2.2⟩⟩⟩
  intro eq
  obtain ⟨w,hw,_⟩ := h
  apply hw
  by_cases e : w = k
  · subst w; simp [replace,eq]
  · simp [replace,e]

theorem opposite_move_tail_is_terminal (a b c : Tree) (ha : Valid G r a)
    (hb : Valid G r b) (hc : Valid G r c)
    (nb : b ≠ a) (nc : c ≠ a) (sep : ¬CutConnected G r b c a)
    (coords : List Head) (hn : coords.Nodup) (hall : ∀ x, x ∈ coords)
    (active : ∀ x : Head, ∃ t : Tree, Valid G r t ∧ a x ≠ t x)
    (y : Head) (f : {e : E // G.head e = y.val}) (ne : a y ≠ f)
    (cy : CutConnected G r c (replace G r a y f) a) :
    ∃ j : Head, j.val = G.tail f.val ∧ ChangesOn G r a b j ∧
      ∀ x : Head, ChangesOn G r a b x → Below G r a x.val j.val := by
  obtain ⟨i,hi⟩ := cut_different_coordinate G r nb
  have bi : ChangesOn G r a b i := ⟨b,cut_connected_refl G r a b hb nb,hi⟩
  have ht := changes_on_direct_terminal_bound G r a b c ha sep coords hn hall y f ne cy bi
  let j : Head := ⟨G.tail f.val,below_nonroot G r a i.property ht⟩
  have pj := (active_head_partition G r a b c ha hb hc nb nc sep coords hn hall j (active j)).1
  refine ⟨j,rfl,pj.resolve_right ?_,fun x hx =>
    changes_on_direct_terminal_bound G r a b c ha sep coords hn hall y f ne cy hx⟩
  intro hcj
  exact (changes_on_incomparable G r a b c ha sep coords hn hall bi hcj).1 ht

#print axioms opposite_move_tail_is_terminal
theorem cut_right_terminal (a b c : Tree) (ha : Valid G r a)
    (hb : Valid G r b) (hc : Valid G r c)
    (nb : b ≠ a) (nc : c ≠ a) (sep : ¬CutConnected G r b c a)
    (coords : List Head) (hn : coords.Nodup) (hall : ∀ x, x ∈ coords)
    (active : ∀ x : Head, ∃ t : Tree, Valid G r t ∧ a x ≠ t x) :
    ∃ j : Head, ChangesOn G r a b j ∧
      ∀ x : Head, ChangesOn G r a b x ↔ Below G r a x.val j.val := by
  obtain ⟨y,ne,cy⟩ := cut_find_direct_move G r a c ha hc nc coords hn hall
  obtain ⟨j,_,jIn,all⟩ := opposite_move_tail_is_terminal G r a b c ha hb hc nb nc sep coords hn hall active y (c y) ne cy
  refine ⟨j,jIn,fun x => ⟨all x,?_⟩⟩
  intro below
  rcases (active_head_partition G r a b c ha hb hc nb nc sep coords hn hall x (active x)).1 with hx | hx
  · exact hx
  · exact False.elim ((changes_on_incomparable G r a b c ha sep coords hn hall jIn hx).2 below)

theorem descendant_depth_eq (a : Tree) (ha : Valid G r a) {x y : V}
    (h : Below G r a x y) :
    validDepth G r a ha x ≤ validDepth G r a ha y ∧
      (validDepth G r a ha x = validDepth G r a ha y → x = y) := by
  induction h with
  | refl => exact ⟨Nat.le_refl _,fun _ => rfl⟩
  | step k _ ih =>
    have p := validDepth_pred G r a ha k
    exact ⟨by omega,fun eq => False.elim (by omega)⟩

theorem below_antisymm (a : Tree) (ha : Valid G r a) {x y : V}
    (h : Below G r a x y) (h' : Below G r a y x) : x = y := by
  exact (descendant_depth_eq G r a ha h).2 (Nat.le_antisymm (descendant_depth_eq G r a ha h).1
    (descendant_depth_eq G r a ha h').1)

theorem usable_tail_ne_head (a : Tree) (ha : Valid G r a)
    (x : Head) (f : {e : E // G.head e = x.val}) (hf : a x = f) :
    G.tail f.val ≠ x.val := by
  intro eq
  have p := validDepth_pred G r a ha x
  rw [hf,eq] at p
  omega

theorem normalized_outgoing_alt (a b c : Tree) (ha : Valid G r a)
    (hb : Valid G r b) (hc : Valid G r c)
    (nb : b ≠ a) (nc : c ≠ a) (sep : ¬CutConnected G r b c a)
    (coords : List Head) (hn : coords.Nodup) (hall : ∀ x, x ∈ coords)
    (active : ∀ x : Head, ∃ t : Tree, Valid G r t ∧ a x ≠ t x)
    (j : Head) (jIn : ChangesOn G r a c j)
    (jMax : ∀ x : Head, ChangesOn G r a c x → Below G r a x.val j.val)
    (x : Head) (xIn : ChangesOn G r a b x)
    (f : {e : E // G.head e = x.val}) (ne : a x ≠ f)
    (usable : ∃ t : Tree, Valid G r t ∧ t x = f) :
    (Below G r a x.val (G.tail f.val) ∧ G.tail f.val ≠ x.val) ∨
      G.tail f.val = j.val := by
  rcases reach_avoid_or_below G r a x ((valid_iff_reach G r a).1 ha (G.tail f.val)) with avoid | below
  · let t := replace G r a x f
    have ht := valid_replace_of_avoid G r a x f ha avoid
    have diff : a x ≠ t x := by
      intro eq
      exact ne (eq.trans (replace_at G r a x f))
    have nt : t ≠ a := by
      intro eq
      exact diff (eq ▸ rfl)
    rcases two_cut_components G r a b c ha hb hc nb nc sep coords hn hall t ht nt with bt | ct
    · have swappedSep : ¬CutConnected G r c b a := fun h => sep (cutConnected_symm G r h)
      obtain ⟨k,he,kIn,kMax⟩ :=
        opposite_move_tail_is_terminal G r a c b ha hc hb nc nb swappedSep coords hn hall active x f ne bt
      exact Or.inr (he.symm.trans (below_antisymm G r a ha (jMax k kIn) (kMax j jIn)))
    · exact False.elim ((changes_on_incomparable G r a b c ha sep coords hn hall xIn ⟨t,ct,diff⟩).1 .refl)
  · obtain ⟨t,ht,tf⟩ := usable
    exact Or.inl ⟨below,usable_tail_ne_head G r t ht x f tf⟩

#print axioms cut_right_terminal
#print axioms normalized_outgoing_alt
def ArmArcShape (a : Tree) (tip other : Head) : Prop :=
  ∀ (x : Head), Below G r a x.val tip.val →
    ∀ (f : {e : E // G.head e = x.val}), a x ≠ f →
      (Below G r a x.val (G.tail f.val) ∧ G.tail f.val ≠ x.val) ∨
      G.tail f.val = other.val

theorem normalized_two_arm_cut (a b c : Tree) (ha : Valid G r a)
    (hb : Valid G r b) (hc : Valid G r c)
    (nb : b ≠ a) (nc : c ≠ a) (sep : ¬CutConnected G r b c a)
    (coords : List Head) (hn : coords.Nodup) (hall : ∀ x, x ∈ coords)
    (active : ∀ x : Head, ∃ t : Tree, Valid G r t ∧ a x ≠ t x)
    (usable : ∀ (x : Head) (e : {e : E // G.head e = x.val}), ∃ t : Tree, Valid G r t ∧ t x = e) :
    ∃ i j : Head,
      (∀ x : Head, ChangesOn G r a b x ↔ Below G r a x.val i.val) ∧
      (∀ x : Head, ChangesOn G r a c x ↔ Below G r a x.val j.val) ∧
      (∀ x : Head, (Below G r a x.val i.val ∨ Below G r a x.val j.val) ∧
        ¬(Below G r a x.val i.val ∧ Below G r a x.val j.val)) ∧
      ArmArcShape G r a i j ∧ ArmArcShape G r a j i := by
  have swappedSep : ¬CutConnected G r c b a := fun h => sep (cutConnected_symm G r h)
  obtain ⟨i,iIn,bi⟩ := cut_right_terminal G r a b c ha hb hc nb nc sep coords hn hall active
  obtain ⟨j,jIn,cj⟩ := cut_right_terminal G r a c b ha hc hb nc nb swappedSep coords hn hall active
  refine ⟨i,j,bi,cj,?_,?_,?_⟩
  · intro x
    simpa only [← bi x,← cj x] using active_head_partition G r a b c ha hb hc nb nc sep coords hn hall x (active x)
  · intro x hx f ne
    exact normalized_outgoing_alt G r a b c ha hb hc nb nc sep coords hn hall active j jIn
      (fun x => (cj x).1) x ((bi x).2 hx) f ne (usable x f)
  · intro x hx f ne
    exact normalized_outgoing_alt G r a c b ha hc hb nc nb swappedSep coords hn hall active i iIn
      (fun x => (bi x).1) x ((cj x).2 hx) f ne (usable x f)

#print axioms normalized_two_arm_cut
end Knuth
