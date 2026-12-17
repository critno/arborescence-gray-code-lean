import Stitch
set_option autoImplicit false
namespace Knuth
variable {V E : Type} (G : Digraph V E) (r : V) [DecidableEq V] [DecidableEq E]
local notation "Tree" => ParentMap G r
local notation "Head" => {y : V // y ≠ r}

/-- Maximal by one more directed edge, not necessarily longest. -/
def MaxPath (p : List E) : Prop :=
  ∃ m, Walk G r m p ∧ (r :: p.map G.head).Nodup ∧
    ∀ d, G.tail d = m → G.head d ∈ r :: p.map G.head

omit [DecidableEq E] [DecidableEq V] in
theorem max_is_path {p : List E} (h : MaxPath G r p) : RootPath G r p := by
  obtain ⟨m,w,nd,_⟩ := h
  exact ⟨m,w,(walk_vertices G w).symm ▸ nd⟩

omit [DecidableEq E] [DecidableEq V] in
theorem extend_max (vs : List V) (cov : ∀ y, y ∈ vs)
    (p : List E) (hp : RootPath G r p) :
    ∃ trail, MaxPath G r (p ++ trail) := by
  classical
  obtain ⟨m,w,nd⟩ := hp
  rw [walk_vertices G w] at nd
  by_cases more : ∃ d, G.tail d = m ∧ G.head d ∉ r :: p.map G.head
  · obtain ⟨d,hd,newVertex⟩ := more
    have ext : Walk G r (G.head d) (p ++ [d]) :=
      walk_append G w (by rw [← hd]; exact .cons d (.nil _))
    have nd' : (r :: (p ++ [d]).map G.head).Nodup := by
      rw [List.map_append,← List.cons_append,List.Nodup,List.pairwise_append]
      refine ⟨nd,by simp,?_⟩
      intro a ha b hb e
      have eq : b = G.head d := List.mem_singleton.mp hb
      exact newVertex ((e.trans eq) ▸ ha)
    have extP : RootPath G r (p ++ [d]) := ⟨_,ext,(walk_vertices G ext).symm ▸ nd'⟩
    have ub := nd_cover_bound (ys := vs) nd' (fun v _ => cov v)
    obtain ⟨trail,h⟩ := extend_max vs cov (p ++ [d]) extP
    rw [List.append_assoc] at h
    exact ⟨[d] ++ trail,h⟩
  · refine ⟨[],?_⟩
    rw [List.append_nil]
    exact ⟨m,w,nd,fun d hd => Classical.byContradiction (fun h => more ⟨d,hd,h⟩)⟩
termination_by vs.length - p.length
decreasing_by
  simp only [List.length_cons,List.length_map,List.length_append,List.length_nil] at ub ⊢
  omega

omit [DecidableEq E] [DecidableEq V] in
theorem root_edges_unique {p : List E} (hp : RootPath G r p)
    {d e : E} (hd : d ∈ p) (he : e ∈ p)
    (td : G.tail d = r) (te : G.tail e = r) : d = e := by
  obtain ⟨m,w,nd⟩ := hp
  cases p with
  | nil => contradiction
  | cons a ps =>
    have ta : G.tail a = r := by cases w; rfl
    rw [List.map_cons,List.cons_append,List.nodup_cons] at nd
    have only : ∀ b ∈ a::ps, G.tail b = r → b = a := by
      intro b hb tb
      rcases List.mem_cons.mp hb with eq | bm
      · exact eq
      · exact (nd.1 (List.mem_append_left _
          (List.mem_map.mpr ⟨b,bm,tb.trans ta.symm⟩))).elim
    exact (only d hd td).trans (only e he te).symm

omit [DecidableEq E] [DecidableEq V] in
theorem first_root_choice (a : Tree) {y : V} (hy : y ≠ r) (h : Reach G r a y) :
    ∃ i : Head, G.tail (a i).val = r := by
  classical
  induction h with
  | root => exact (hy rfl).elim
  | step x _ ih =>
    by_cases t : G.tail (a x).val = r
    · exact ⟨x,t⟩
    · exact ih t

omit [DecidableEq E] in
theorem extra_root_choice (red : Reduced G r) (a : Tree) (ha : Valid G r a)
    (p : List E) (hp : RootPath G r p) (x : Head) :
    ∃ (y : Head) (e : {d : E // G.head d = y.val}), G.tail e.val = r ∧ e.val ∉ p := by
  classical
  obtain ⟨i,hi⟩ := first_root_choice G r a x.property ((valid_iff_reach G r a).mp ha _)
  by_cases c : (a i).val ∈ p
  · obtain ⟨b,hb,ne⟩ := red.mobile i (a i)
    obtain ⟨j,hj⟩ := first_root_choice G r b x.property ((valid_iff_reach G r b).mp hb _)
    refine ⟨j,b j,hj,?_⟩
    intro cj
    have eq := root_edges_unique G r hp cj c hj hi
    exact ne (Subtype.ext (chosen_identify G r b i ⟨j,eq⟩ (a i).property))
  · exact ⟨i,a i,hi,c⟩

omit [DecidableEq E] in
theorem no_head_done (a : Tree) (ha : Valid G r a) (none : ¬ ∃ _ : Head, True) :
    SolvesA G r := by
  intro p hp _
  obtain ⟨b,hb,sel⟩ := feasible_root_path G r a ha p hp
  refine ⟨[b],by simp,?_,trivial,b,[],rfl,sel⟩
  intro c
  have eq : c = b := funext fun x => False.elim (none ⟨x,trivial⟩)
  subst c
  exact ⟨fun _ => hb,fun _ => List.mem_cons_self⟩

def Bad (p : List E) : Prop := ¬ ∃ l, ListsAll G r p l

/-- All assumptions except the claimed failure are independently justified
    for a hypothetical least counterexample. -/
structure ReducedFailure (vs : List V) (n : Nat) (p : List E) : Prop where
  nd : vs.Nodup
  cover : ∀ y, y ∈ vs
  bound : TreeBound G r n
  smaller : SmallerA (vs.length+n)
  reduced : Reduced G r
  live : ∃ a : Tree, Valid G r a
  maximal : MaxPath G r p
  bad : Bad G r p

omit [DecidableEq E] in
theorem bad_extends (p trail : List E) (h : Bad G r p) : Bad G r (p ++ trail) := by
  rintro ⟨l,nd,cov,adj,y,t,eq,sel⟩
  exact h ⟨l,nd,cov,adj,y,t,eq,fun d hd => sel d (List.mem_append_left _ hd)⟩

section 
variable {vs : List V} {n : Nat} {p : List E}
variable (C : ReducedFailure G r vs n p)
include C

omit [DecidableEq E] in
theorem failure_has_root :
    ∃ (x : Head) (e : {d : E // G.head d = x.val}), G.tail e.val = r ∧ e.val ∉ p := by
  classical
  obtain ⟨a,ha⟩ := C.live
  have hp := max_is_path G r C.maximal
  by_cases h : ∃ _ : Head, True
  · obtain ⟨x,_⟩ := h
    exact extra_root_choice G r C.reduced a ha p hp x
  · exact False.elim (C.bad (no_head_done G r a ha h p hp C.live))

theorem root_inside (x : Head) (e : {d : E // G.head d = x.val}) (he : G.tail e.val = r) :
    x.val ∈ p.map G.head := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨w,hw,avoid⟩ := C.reduced.mobile x e
  apply C.bad
  exact A_step_outside G r vs n C.nd C.cover C.bound C.smaller x e he w hw avoid p
    (max_is_path G r C.maximal) (fun d hd eq => hn (List.mem_map.mpr ⟨d,hd,eq⟩))

theorem order_at_extra (x : Head) (e : {d : E // G.head d = x.val}) (he : G.tail e.val = r)
    (notIn : e.val ∉ p) :
    ∃ (Y : Tree) (tail : List Tree), Extends G r Y p ∧ DeletionOrder G r x e (Y::tail) := by
  obtain ⟨w,hw,avoid⟩ := C.reduced.mobile x e
  have D := deletion_smaller G r vs n C.nd C.cover C.bound C.smaller e.val (replace G r w x e)
    (valid_replace_root G r w x e he hw) (chosen_after_replace_at G r w x e)
  exact deletion_order G r x e D p (max_is_path G r C.maximal) notIn w hw avoid

theorem fixed_root_choice (x : Head) (e : {d : E // G.head d = x.val}) (he : G.tail e.val = r)
    (Y : Tree) (rest : List Tree) (first : Extends G r Y p)
    (base : DeletionOrder G r x e (Y::rest)) (q : Tree) (tl : (Y::rest).getLast? = some q) :
    Y x = q x := by
  apply Classical.byContradiction
  intro h
  obtain ⟨w,hw,avoid⟩ := C.reduced.mobile x e
  have H := aux_smaller G r vs n C.nd C.cover C.bound C.smaller x e he (G.tail (q x).val) w hw avoid
  exact C.bad (free_start_split G r vs C.nd C.cover x e he p Y rest first base q tl H
    (fun eq => (h eq).elim))

theorem forced_aux_live (x : Head) (e f : {d : E // G.head d = x.val}) (he : G.tail e.val = r)
    (ne : f ≠ e) (Y : Tree) (rest : List Tree) (first : Extends G r Y p)
    (base : DeletionOrder G r x e (Y::rest)) :
    ∃ b, Valid (auxGraph G r (G.tail f.val)) x.val b := by
  apply Classical.byContradiction
  intro empty
  exact C.bad (noAuxGraph_lists_all G r x f e ne he p Y rest first base.1 base.2.1 base.2.2 empty)

theorem all_starts_blocked (x : Head) (e f : {d : E // G.head d = x.val})
    (he : G.tail e.val = r) (ne : f ≠ e) (Q : List Tree)
    (base : DeletionOrder G r x e Q)
    (Y X : Tree) (first : Extends G r Y p) (candidate : Seam G r x e f X) :
    ¬ Front G r x f Q false Y X := by
  intro front
  exact C.bad (GrayFrom.provide G r (complete_front G r x e f he ne Q base false Y X candidate front) first)

theorem all_seams_odd (x : Head) (e f : {d : E // G.head d = x.val})
    (he : G.tail e.val = r) (ne : f ≠ e) (Q : List Tree)
    (base : DeletionOrder G r x e Q)
    (Y X : Tree) (first : Extends G r Y p) (hd : Q.head? = some Y)
    (all : ∀ t ∈ Q, t x = f) (candidate : Seam G r x e f X) :
    ¬∃ k, (select (fun y => y ≠ r) vs).countP (diffMark G r Y X) = k+k := by
  intro ev
  have front := hamming_front G r vs C.nd C.cover x e f ne Q base Y X hd all candidate.1 candidate.2.1 ev
  exact all_starts_blocked G r C x e f he ne Q base Y X first candidate front

end
end Knuth
#print axioms Knuth.failure_has_root
#print axioms Knuth.root_inside
#print axioms Knuth.fixed_root_choice
#print axioms Knuth.all_seams_odd
