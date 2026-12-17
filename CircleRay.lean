import CircleBit
set_option autoImplicit false
namespace Knuth.Circle
open Reference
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

variable {vs : List V} {n : Nat} [DecidableEq E]

theorem choose_bit (C : Minor G r vs n) (on : Below G r p r x.val) (ne : e ≠ p x)
    (Y : Tree) (gap : Gap G r p Y) (yx : Y x = p x) :
    ∃ bit, Gap G r p (origTrack G r x e (bit,Y)) ∧ Odd G r p (origTrack G r x e (bit,Y)) := by
  let xs := select (fun y => y ≠ r) vs
  have cov : ∀ i : Head, i ∈ xs := fun i => (mem_select _ _ i).mpr (C.cov _)
  have nd : xs.Nodup := nodup_select _ _ C.nd
  let m := xs.countP (diffMark G r p Y)
  by_cases h : m = m/2 + m/2 + 1
  · exact ⟨false,gap,xs,nd,cov,m/2,h⟩
  let y := replace G r Y x e
  have ye : y x = e := replace_at _ _ _ _ _
  refine ⟨true,?_,xs,nd,cov,m/2,?_⟩
  · obtain ⟨j,en,all⟩ := gap
    have jx : j ≠ x := by rintro rfl; exact en.1 on
    refine ⟨j,?_,?_⟩
    · change Entry G r p j (replace G r Y x e j)
      rw [replace_away _ _ _ _ _ _ jx]
      exact en
    · intro i ni ij
      have ix : i ≠ x := by rintro rfl; exact ni on
      exact (replace_away _ _ _ _ _ _ ix).trans (all i ni ij)
  · change xs.countP (diffMark G r p y) = _
    rw [count_symm,difference_count_replace G r y p xs nd x (cov _) (by rw [ye]; exact ne)]
    have eq : replace G r y x (p x) = Y := by rw [← yx]; exact replace_restore G r Y x e
    rw [eq,count_symm]
    unfold m at *
    omega

omit [DecidableEq V] [DecidableEq E] in
theorem row_fixed (ring : Ring G r p) (on : Below G r p r x.val) (ne : e ≠ p x)
    (t : Tree) (avoid : t x ≠ e) : t x = p x := by
  exact Classical.byContradiction (fun neq => avoid (ring.path x on _ _ neq ne))

theorem ray_order (C : Minor G r vs n) (ring : Ring G r p) (on : Below G r p r x.val)
    (ne : e ≠ p x) (j : Head) (g : {d : E // G.head d = j.val}) (en : Entry G r p j g) :
    ∃ (Y : Tree) (tl : List Tree), DeletionOrder G r x e (Y::tl) ∧
      Gap G r p Y ∧ ∀ i : Head, ¬ Below G r p r i.val → i ≠ j → Y i = p i := by
  let a := replace G r p j g
  obtain ⟨va,bef⟩ := full_tree G r ring j g en
  have xj : x ≠ j := by rintro rfl; exact en.1 on
  have avoids : a x ≠ e := fun h => ne (h.symm.trans (replace_away _ _ _ _ _ _ xj))
  obtain ⟨l,walk,sel,nd⟩ := selected_root_path G r a va (G.tail (p j).val)
  have miss : e.val ∉ l := fun m => avoids (Subtype.ext (chosen_identify G r a x (sel _ m) e.property))
  have sol : SolvesA (deleteArcGraph G e.val) r := C.kept G r (fun d => d ≠ e.val)
  obtain ⟨Y,tl,mark,ord⟩ := deletion_order G r x e sol l ⟨_,walk,nd⟩ miss a va avoids
  have eq : ∀ i : Head, ¬Below G r p r i.val → Y i = a i :=
    fun i k => selected_agrees G r mark sel i (on_selected_walk G r a i walk sel (bef _ k))
  have same : ∀ i : Head, ¬ Below G r p r i.val → i ≠ j → Y i = p i :=
    fun i h ij => (eq i h).trans (replace_away _ _ _ _ _ _ ij)
  exact ⟨Y,tl,ord,⟨j,by rw [eq j en.1,show a j = g from replace_at _ _ _ _ _]; exact en,same⟩,same⟩

omit [DecidableEq E] in
theorem seen_entry (t : Tree) (v : Valid G r t)
    (h : Head) (off : ¬Below G r p r h.val) :
    ∃ i : Head, Entry G r p i (t i) ∧ Below G r t i.val h.val := by
  classical
  have aux : ∀ y, Reach G r t y → (¬Below G r p r y) →
      ∃ i : Head, Entry G r p i (t i) ∧ Below G r t i.val y := by
    intro y rch
    induction rch with
    | root => exact fun d => (d .refl).elim
    | step i _ ih =>
      intro d
      by_cases ok : Below G r p r (G.tail (t i).val)
      · exact ⟨i,⟨d,ok⟩,.refl⟩
      obtain ⟨j,en,w⟩ := ih ok
      exact ⟨j,en,.step i w⟩
  exact aux _ ((valid_iff_reach G r t).mp v _) off


def Several (p : Tree) : Prop :=
  ∀ i : Head, ∃ j : Head, j ≠ i ∧ ∃ g, Entry G r p j g

theorem many_case (C : Minor G r vs n) (ring : Ring G r p) (on : Below G r p r x.val)
    (ne : e ≠ p x) (rt : G.tail e.val = r)
    (h : Head) (rich : Many G r h) (many : Several G r p) : Goal G r p := by
  have off : ¬ Below G r p r h.val := by
    intro u
    obtain ⟨t,_,d,_⟩ := rich (p h) (p h)
    obtain ⟨w,_,a,b⟩ := rich (p h) (t h)
    exact b (ring.path _ u _ _ a d)
  have hx : h ≠ x := by rintro rfl; exact off on
  have tri := force_path G r p on off rich
  have forced := row_fixed G r p x e ring on ne
  by_cases live : ∃ b, Valid H x.val b
  case neg =>
    obtain ⟨j,g,en⟩ := entry_exists G r C ring
    obtain ⟨Y,tl,ord,gap,_⟩ := ray_order G r p x e C ring on ne j g en
    have fy := forced Y ((ord.2.1 _).mp List.mem_cons_self).2
    obtain ⟨b,gap',odd⟩ := choose_bit G r p x e C on ne Y gap fy
    exact ⟨_,no_aux_bit G r b x (p x) e (Ne.symm ne) rt Y tl fy ord.1 ord.2.1 ord.2.2
      (noAux_condition_of_empty G r x e (p x) rt live),gap',odd⟩
  obtain ⟨k,g,ek⟩ := entry_exists G r C ring
  have xk : x ≠ k := by rintro rfl; exact ek.1 on
  obtain ⟨X,s⟩ := seam_exists G r x e (p x) rt (C.aux G r x e rt _) live
    _ (full_tree G r ring k g ek).1 (replace_away _ _ _ _ _ _ xk)
  obtain ⟨i,entry,bef⟩ := seen_entry G r p X s.1 h off
  obtain ⟨j,ji,d,en⟩ := many i
  obtain ⟨Y,tl,ord,gap,same⟩ := ray_order G r p x e C ring on ne j d en
  have rows : ∀ t ∈ Y::tl, t x = p x := fun t m => forced _ ((ord.2.1 _).mp m).2
  have fy := rows Y List.mem_cons_self
  obtain ⟨b,gap',odd⟩ := choose_bit G r p x e C on ne Y gap fy
  have vy : Fibre G r x (p x) Y := ⟨((ord.2.1 _).mp List.mem_cons_self).1,fy⟩
  rcases lock_or_path G r vs C.nd C.cov b h hx tri Y X vy ⟨s.1,s.2.1⟩ with path|lock
  · have fr := arbitrary_front G r x e (p x) (Ne.symm ne) Y X tl ord rows b path
    exact ⟨_,complete_front G r x e (p x) rt (Ne.symm ne) _ ord b Y X s fr,gap',odd⟩
  · exact (entry_ne G r entry ((lock i bef).trans (same _ entry.1 (Ne.symm ji)))).elim

end Knuth.Circle
#print axioms Knuth.Circle.many_case

