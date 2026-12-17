import LeafBypass
set_option autoImplicit false
namespace Knuth
variable {V E : Type} (G : Digraph V E) (r : V) [DecidableEq V] [DecidableEq E]
local notation "Tree" => ParentMap G r
local notation "Head" => {y : V // y ≠ r}


/- No canonical choice of coordinates is needed to transport a path. -/
omit [DecidableEq V] [DecidableEq E] in
theorem selected_agrees {p : List E} {a b : Tree}
    (ha : Extends G r a p) (hb : Extends G r b p) (x : Head)
    (hx : x.val ∈ p.map G.head) : a x = b x := by
  obtain ⟨d,hd,eq⟩ := List.mem_map.mp hx
  exact Subtype.ext ((chosen_identify G r a x (ha d hd) eq).trans
    (chosen_identify G r b x (hb d hd) eq).symm)

omit [DecidableEq V] [DecidableEq E] in
theorem selected_by_agreement {p : List E} {a b : Tree} (ha : Extends G r a p)
    (eq : ∀ x : Head, x.val ∈ p.map G.head → b x = a x) : Extends G r b p := by
  intro d hd
  obtain ⟨x,hx⟩ := ha d hd
  have inP : x.val ∈ p.map G.head :=
    List.mem_map.mpr ⟨d,hd,by rw [← hx,(a x).property]⟩
  exact ⟨x,(congrArg Subtype.val (eq x inP)).trans hx⟩

/-- Copy a rooted path from a, using all of b outside its heads. -/
def pathOverlay (p : List E) (a b : Tree) : Tree :=
  fun x => if x.val ∈ p.map G.head then a x else b x

omit [DecidableEq E] in
theorem overlay_valid {p : List E} {m : V} (w : Walk G r m p)
    (a b : Tree) (ha : Valid G r a) (hb : Valid G r b)
    (sel : Extends G r a p) : Valid G r (pathOverlay G r p a b) := by
  have closed : ∀ x : Head, x.val ∈ p.map G.head →
      G.tail (a x).val ∈ r :: p.map G.head := by
    intro x hx
    obtain ⟨e,he,eq⟩ := List.mem_map.mp hx
    rw [chosen_identify G r a x (sel e he) eq,← walk_vertices G w]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨e,he,rfl⟩)
  have inside : ∀ v, Reach G r a v → v ∈ r :: p.map G.head →
      Reach G r (pathOverlay G r p a b) v := by
    intro v hv
    induction hv with
    | root => exact fun _ => .root
    | step x _ ih =>
      intro hx
      have h := (List.mem_cons.mp hx).resolve_left x.property
      exact .step x (by simpa [pathOverlay,h] using ih (closed x h))
  apply (valid_iff_reach G r _).mpr
  intro v
  have h := (valid_iff_reach G r b).mp hb v
  induction h with
  | root => exact .root
  | step x _ ih =>
    by_cases hx : x.val ∈ p.map G.head
    · exact inside _ ((valid_iff_reach G r a).mp ha _) (List.mem_cons_of_mem _ hx)
    exact .step x (by simpa [pathOverlay,hx] using ih)

omit [DecidableEq E] in
theorem outside_label_usable (red : Reduced G r) {p : List E} {m : V} (w : Walk G r m p)
    (a : Tree) (ha : Valid G r a) (sel : Extends G r a p) (x : Head)
    (hx : x.val ∉ p.map G.head) (e : {d : E // G.head d = x.val}) :
    ∃ b : Tree, Valid G r b ∧ Extends G r b p ∧ b x = e := by
  obtain ⟨b,hb,chosen⟩ := red.used e.val
  refine ⟨pathOverlay G r p a b,overlay_valid G r w a b ha hb sel,
    selected_by_agreement G r sel (fun y hy => by simp [pathOverlay,hy]),?_⟩
  simpa [pathOverlay,hx] using (show b x = e from Subtype.ext (chosen_identify G r b x chosen e.property))

theorem path_neighbour (vs : List V) (nd : vs.Nodup) (cov : ∀ y, y ∈ vs)
    (red : Reduced G r) {p : List E} {m : V} (w : Walk G r m p)
    (a : Tree) (ha : Valid G r a) (sel : Extends G r a p) (x : Head)
    (hx : x.val ∉ p.map G.head) :
    ∃ z : Tree, Valid G r z ∧ Extends G r z p ∧ Exchange G r a z := by
  obtain ⟨c,_,diff⟩ := red.mobile x (a x)
  obtain ⟨b,hb,sb,bx⟩ := outside_label_usable G r red w a ha sel x hx (c x)
  have ne : b ≠ a := fun e => diff (bx.symm.trans (congrArg (fun t : Tree => t x) e))
  obtain ⟨z,hz,ex,selz⟩ := first_hamming_move G r vs nd cov a b ha hb ne
  refine ⟨z,hz,selected_by_agreement G r sel ?_,ex⟩
  intro k hk
  exact (selz k).elim id (fun eq => eq.trans (selected_agrees G r sb sel k hk))

/-- An elimination principle for counterexamples with all reductions
    already discharged, including the extension to a maximal path. -/
theorem induction_failure
    (step : ∀ (U F : Type) [DecidableEq U] [DecidableEq F] (D : Digraph U F) (s : U)
        (vs : List U) (n : Nat) (p : List F), ReducedFailure D s vs n p → False) :
    GeneralKnuth := by
  apply induction_reduced
  intro U F iU iF D s vs n nd cov bound ih red p hp live
  apply Classical.byContradiction
  intro bad
  obtain ⟨trail,ht⟩ := extend_max D s vs cov p hp
  exact step U F D s vs n (p ++ trail)
    ⟨nd,cov,bound,ih,red,live,ht,bad_extends D s p trail bad⟩

end Knuth
#print axioms Knuth.outside_label_usable
#print axioms Knuth.path_neighbour
#print axioms Knuth.induction_failure

