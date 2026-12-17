import CircleBasis
set_option autoImplicit false
namespace Knuth.Circle
open Reference
variable {V E : Type} (G : Digraph V E) (r : V)
local notation "Head" => {y : V // y ≠ r}
local notation "Tree" => ParentMap G r


variable [DecidableEq V] [DecidableEq E]

structure Minor (vs : List V) (n : Nat) : Prop where
  nd : vs.Nodup
  cov : ∀ y, y ∈ vs
  bd : TreeBound G r n
  ih : SmallerA (vs.length+n+1)
  live : ∃ t, Valid G r t

def Before (m : Nat) : Prop :=
  ∀ (V E : Type) [DecidableEq V] [DecidableEq E] (G : Digraph V E) (r : V)
    (vs : List V) (n : Nat) (p : ParentMap G r), Minor G r vs n → Ring G r p →
      vs.length + n < m → Goal G r p

variable {vs : List V} {n : Nat} {p : ParentMap G r}

omit [DecidableEq V] in
theorem count_symm (a b : Tree) (xs : List Head) :
    xs.countP (diffMark G r a b) = xs.countP (diffMark G r b a) := by
  apply List.countP_congr
  intro i _
  simp only [diffMark,ne_comm]

theorem odd_locus {a b : Tree} (C : Minor G r vs n) (j : Head) (ne : a j ≠ b j)
    (eq : ∀ i, i ≠ j → a i = b i) : Odd G r a b := by
  let xs := select (fun y => y ≠ r) vs
  have cov : ∀ i : Head, i ∈ xs := fun i => (mem_select _ _ i).mpr (C.cov _)
  have nd : xs.Nodup := nodup_select _ _ C.nd
  refine ⟨xs,nd,cov,0,?_⟩
  rw [difference_count_replace G r a b xs nd j (cov _) ne]
  have same : replace G r a j (b j) = b := by
    funext i
    by_cases h : i = j
    · subst i; exact replace_at _ _ _ _ _
    · exact (replace_away G r a j _ i h).trans (eq i h)
  rw [same]
  simp [diffMark]

theorem optimal_goal (C : Minor G r vs n) (t : Tree)
    (gr : GrayFrom G r t) (j : Head) (en : Entry G r p j (t j))
    (same : ∀ i, i ≠ j → t i = p i) : Goal G r p :=
  ⟨t,gr,⟨j,en,fun i _ => same i⟩,
    odd_locus G r C j (Ne.symm (entry_ne G r en)) (fun i h => (same i h).symm)⟩

theorem faithful_goal (C : Minor G r vs n) (ring : Ring G r p) (t : Tree)
    (gr : GrayFrom G r t) (ok : Faithful G r p t) : Goal G r p := by
  obtain ⟨i,en⟩ := reachable_gap G r ((valid_iff_reach G r t).mp (gray_valid G r gr)) ring
  refine optimal_goal G r C t gr i en ?_
  intro j h
  by_cases root : Below G r p r j.val
  · exact (joint_strip G r j (faithful_on_root G r ok root) j.property).1
  · have b := gap_forward G r ring.inj ok i (entry_ne G r en) (ring.all _ _ en.1 root)
    exact (joint_strip G r j b.1 (fun q => h (Subtype.ext q))).1

omit [DecidableEq E] in
theorem path_forced (sol : SolvesA G r) (t : Tree) (ht : Valid G r t) (m : V) :
    ∃ Y, GrayFrom G r Y ∧ ∀ i : Head, Below G r t i.val m → Y i = t i := by
  obtain ⟨l,w,k,d⟩ := selected_root_path G r t ht m
  obtain ⟨_,nd,cov,adj,Y,tl,rfl,f⟩ := sol l ⟨m,w,d⟩ ⟨t,ht⟩
  exact ⟨Y,⟨Y::tl,nd,cov,adj,rfl⟩,
    fun i b => selected_agrees G r f k i (on_selected_walk G r t i w k b)⟩

omit [DecidableEq E] in
theorem path_full (sol : SolvesA G r) (vs : List V) (cov : ∀ y, y ∈ vs)
    (t : Tree) (ht : Valid G r t) (inj : Injective G r t) : GrayFrom G r t := by
  obtain ⟨v,_,last⟩ := last_on_ray G r t inj vs cov
  obtain ⟨Y,gr,fix⟩ := path_forced G r sol t ht v
  have eq : Y = t := funext fun i => fix i (last _ (valid_below G r t ht _))
  exact eq ▸ gr

theorem Minor.sol (C : Minor G r vs n) : SolvesA G r :=
  C.ih _ _ G r vs n C.nd C.cov C.bd (Nat.lt_succ_self _)

theorem Minor.kept (C : Minor G r vs n) (keep : E → Prop) :
    SolvesA (Prune.D G keep) r := by
  have b := tree_bound_lift G r (Prune.D G keep) r C.bd
    (Prune.lift G r keep) (fun _ _ _ _ => Prune.lift_inj G r keep)
    (fun t => (Prune.lift_valid G r keep t).mpr)
  exact C.ih _ _ _ _ vs n C.nd C.cov b (Nat.lt_succ_self _)

theorem Minor.aux (C : Minor G r vs n) (x : Head)
    (e : {d : E // G.head d = x.val}) (rt : G.tail e.val = r) (z : V) :
    SolvesA (auxGraph G r z) x.val := by
  have b := tree_bound_lift G r (auxGraph G r z) x.val C.bd
    (fromAux G r x e z) (fun _ _ _ _ => fromAux_injective G r x e z)
    (fromAux_valid_of_valid G r x e rt z)
  exact C.ih _ _ _ _ vs n C.nd C.cov b (Nat.lt_succ_self _)

omit [DecidableEq E] in
theorem entry_exists (C : Minor G r vs n) (ring : Ring G r p) :
    ∃ i, ∃ d, Entry G r p i d := by
  obtain ⟨t,ht⟩ := C.live
  obtain ⟨i,e⟩ := reachable_gap G r ((valid_iff_reach G r t).mp ht) ring
  exact ⟨i,t i,e⟩

omit [DecidableEq E] in
theorem ring_exposes (ring : Ring G r p)
    (j : Head) (d : {e : E // G.head e = j.val}) (en : Entry G r p j d)
    (i : Head) (h : ¬ Below G r p r i.val) :
    Below G r (replace G r p j d) j.val i.val :=
  joint_right G r (through_gap G r ring j en.1 (fun i _ ne => replace_away G r p j d i ne) h)

end Knuth.Circle

