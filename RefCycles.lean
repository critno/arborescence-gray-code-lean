import RefBasis

set_option autoImplicit false
namespace Knuth.Reference
variable {V E : Type} (G : Digraph V E) (r : V)
local notation "Head" => {y : V // y ≠ r}
local notation "Tree" => ParentMap G r

theorem below_walk (p : Tree) {a b : V} {l : List E} (w : Walk G a b l)
    (all : Extends G r p l) : Below G r p a b := by
  induction w with
  | nil => exact .refl
  | cons d w ih =>
    have one : Below G r p (G.tail d) (G.head d) := by
      obtain ⟨i,e⟩ := all d List.mem_cons_self
      rw [← e,(p i).property]
      exact .step i .refl
    exact below_trans G r p one (ih (fun e h => all e (List.mem_cons_of_mem _ h)))

theorem through_visit (p : Tree) {a b : V} {l : List E}
    (w : Walk G a b l) (all : Extends G r p l)
    {y : V} (inL : y ∈ l.map G.head) :
    Below G r p a y ∧ Below G r p y b := by
  obtain ⟨d,L,R,eq,h,u,v⟩ := split_walk_at_head G w y inL
  subst l
  have step : Below G r p (G.tail d) y := by
    obtain ⟨i,e⟩ := all d (List.mem_append_right _ List.mem_cons_self)
    rw [← e,← h,← e,(p i).property]
    exact .step i .refl
  exact ⟨below_trans G r p (below_walk G r p u (fun e he =>
    all e (List.mem_append_left _ he))) step,
    below_walk G r p v (fun e he => all e (List.mem_append_right _
      (List.mem_cons_of_mem _ he)))⟩

/-- Every reference root walk is preserved, independent of the number of cycles. -/
theorem root_kept {p t : Tree} (ok : Faithful G r p t) {b : V} {l : List E}
    (w : Walk G r b l) (all : Extends G r p l) : Extends G r t l := by
  intro d hd
  obtain ⟨i,e⟩ := all d hd
  have reach := (through_visit G r p w all (List.mem_map.mpr
    ⟨d,hd,e ▸ (p i).property⟩ : i.val ∈ l.map G.head)).1
  exact ⟨i, (congrArg Subtype.val (joint_strip G r i (faithful_on_root G r ok reach)
    i.property).1).trans e⟩

variable [DecidableEq V]

/-- On every nonempty reference cycle (not necessarily the only one),
    the tree misses exactly one incoming label. -/
theorem one_gap {p t : Tree} (inj : Injective G r p)
    (ok : Faithful G r p t) (ht : Valid G r t) {a : V} {l : List E}
    (nonempty : l ≠ []) (w : Walk G a a l) (all : Extends G r p l) :
    ∃ i : Head, i.val ∈ l.map G.head ∧ t i ≠ p i ∧
      ∀ j : Head, j.val ∈ l.map G.head → j ≠ i → t j = p j := by
  classical
  have missing : ∃ i : Head, i.val ∈ l.map G.head ∧ t i ≠ p i := by
    apply Classical.byContradiction
    intro no
    have chosen : Extends G r t l := by
      intro d hd
      obtain ⟨i,e⟩ := all d hd
      have eq : t i = p i := Classical.byContradiction
        (fun ne => no ⟨i,List.mem_map.mpr ⟨d,hd,e ▸ (p i).property⟩,ne⟩)
      exact ⟨i, (congrArg Subtype.val eq).trans e⟩
    have depth := validDepth_depth G r t ht a
    have absurd := depth_unique G r t depth (chosen_walk_depth G r t w depth chosen).1
    have npos : l.length ≠ 0 := fun h => nonempty (List.length_eq_zero_iff.mp h)
    omega
  obtain ⟨i,hi,ne⟩ := missing
  refine ⟨i,hi,ne,?_⟩
  intro j hj different
  have d := below_trans G r p (through_visit G r p w all hi).2
    (through_visit G r p w all hj).1
  exact (joint_strip G r j (gap_forward G r inj ok i ne d).1
    (fun e => different (Subtype.ext e))).1

theorem gap_other {p a b : Tree} (fa : Faithful G r p a) (hb : Valid G r b)
    (i : Head) (ne : a i ≠ p i) :
    ∃ j : Head, b j ≠ p j ∧ Joint G r p a i.val j.val := by
  classical
  apply Classical.byContradiction
  intro no
  have same : ∀ j : Head, Joint G r p a i.val j.val → b j = p j :=
    fun j h => Classical.byContradiction (fun ne => no ⟨j,ne,h⟩)
  have depth : ∀ y, Joint G r p a i.val y →
      validDepth G r b hb i.val ≤ validDepth G r b hb y := by
    intro y h
    induction h with
    | refl => exact Nat.le_refl _
    | step j hj d ih =>
      have lt := validDepth_pred G r b hb j
      rw [same j (.step j hj d)] at lt
      omega
  have lt := validDepth_pred G r b hb i
  rw [same i .refl] at lt
  have bad := depth _ (fa i ne)
  omega

variable [DecidableEq E]

theorem gap_minimum {p a b : Tree} (fa : Faithful G r p a) (hb : Valid G r b)
    (xs : List Head) (nd : xs.Nodup) (cov : ∀ i, i ∈ xs) :
    (xs.filter (diffMark G r a p)).length ≤ (xs.filter (diffMark G r b p)).length := by
  classical
  let f : Head → Head := fun i =>
    if h : a i ≠ p i then Classical.choose (gap_other G r fa hb i h) else i
  have spec : ∀ i ∈ xs.filter (diffMark G r a p),
      (a i ≠ p i) ∧ b (f i) ≠ p (f i) ∧ Joint G r p a i.val (f i).val := by
    intro i hi
    have ne : a i ≠ p i := of_decide_eq_true (List.mem_filter.mp hi).2
    have he : f i = Classical.choose (gap_other G r fa hb i ne) := dif_pos ne
    exact ⟨ne,by rw [he]; exact Classical.choose_spec (gap_other G r fa hb i ne)⟩
  have nd' := nodup_map_mem (xs.filter (diffMark G r a p)) f (nd.filter _) (by
    intro i hi j hj eq
    have si := spec i hi
    have sj := spec j hj
    exact gap_disjoint G r si.1 sj.1 si.2.2 (by rw [eq]; exact sj.2.2))
  rw [← List.length_map (f := f)]
  apply nd_cover_bound nd'
  intro y hy
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
  exact List.mem_filter.mpr ⟨cov _,decide_eq_true (spec i hi).2.1⟩

omit [DecidableEq V] in
theorem distance_xor {p : Tree} (two : Binary G r p) (a b : Tree) (xs : List Head) :
    ∃ m, xs.countP (diffMark G r a b) + m + m =
      (xs.filter (diffMark G r a p)).length + (xs.filter (diffMark G r b p)).length := by
  induction xs with
  | nil => exact ⟨0,rfl⟩
  | cons i xs ih =>
    obtain ⟨m,eq⟩ := ih
    by_cases ha : a i = p i
    · by_cases hb : b i = p i
      · exact ⟨m,by simpa [List.countP_cons,diffMark,ha,hb] using eq⟩
      · refine ⟨m,?_⟩
        simp [List.countP_cons,diffMark,ha,hb,Ne.symm hb] at eq ⊢
        omega
    · by_cases hb : b i = p i
      · refine ⟨m,?_⟩
        simp [List.countP_cons,diffMark,ha,hb] at eq ⊢
        omega
      · have dab := two i _ _ ha hb
        refine ⟨m+1,?_⟩
        simp [List.countP_cons,diffMark,ha,hb,dab] at eq ⊢
        omega

theorem parity {p a b : Tree} (two : Binary G r p) (ha : Valid G r a) (hb : Valid G r b)
    (fa : Faithful G r p a) (fb : Faithful G r p b)
    (xs : List Head) (nd : xs.Nodup) (cov : ∀ i, i ∈ xs) :
    ∃ k, xs.countP (diffMark G r a b) = k+k := by
  have ab := gap_minimum G r fa hb xs nd cov
  have ba := gap_minimum G r fb ha xs nd cov
  obtain ⟨m,eq⟩ := distance_xor G r two a b xs
  exact ⟨(xs.filter (diffMark G r a p)).length - m,by omega⟩
end Knuth.Reference
#print axioms Knuth.Reference.one_gap
#print axioms Knuth.Reference.parity

