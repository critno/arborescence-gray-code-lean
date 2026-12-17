import ExtendedArm
set_option autoImplicit false
namespace Knuth
variable {V E : Type} (G : Digraph V E) (r : V) [DecidableEq V] [DecidableEq E]
local notation "Tree" => ParentMap G r
local notation "Head" => {y : V // y ≠ r}



theorem walk_carry {A : Type} {R : A → A → Prop} (P : A → Prop)
    (L : List A) (a : A) (hd : L.head? = some a) (adj : Adjacent R L)
    (pa : P a) (step : ∀ y ∈ L, ∀ z ∈ L, P y → R y z → P z) : ∀ y ∈ L, P y := by
  induction L generalizing a with
  | nil => simp
  | cons b l ih =>
    have ba := Option.some.inj hd
    subst b
    intro y m
    rcases List.mem_cons.mp m with eq|m
    · exact eq.symm ▸ pa
    cases l with
    | nil => contradiction
    | cons c l =>
      exact ih c rfl adj.2 (step a (by simp) c (by simp) pa adj.1)
        (fun i mi j mj => step i (List.mem_cons_of_mem _ mi) j (List.mem_cons_of_mem _ mj)) y m

/-- Replace a tail whose initial state is shared with an already verified prefix. -/
theorem attach_chain {A : Type} {R : A → A → Prop} {P L : List A} {z : A}
    (ap : Adjacent R (P ++ [z])) (hd : L.head? = some z)
    (al : Adjacent R L) : Adjacent R (P ++ L) := by
  obtain ⟨p,_,j⟩ := adjacent_append_parts P [z] ap
  apply adjacent_append P L p al
  intro a b ha hb
  have e0 := Option.some.inj (hb.symm.trans hd)
  subst b
  exact j a z ha rfl

variable {vs : List V} {n : Nat} {p : List E} {x : {y : V // y ≠ r}}
variable {e f : {d : E // G.head d = x.val}} {Q : List (ParentMap G r)} {Y q T : ParentMap G r}
variable {b : {y : V // y ≠ r}}
namespace CutFrame
variable (C : CutFrame G r vs n p x e f Q Y q T b)
include C
local notation "d" => C.rank G r
local notation "dT" => validDepth G r T (And.left (C.vt G r))


theorem deletion_arms {s : Nat} (an : C.Anchor G r s) {u : Tree}
    (vu : Valid G r u) (ue : u x ≠ e) :
    (Fibre G r x f u ∧ C.Upper G r u) ∨ On G r T (C.extended G r s) u := by
  by_cases uf : u x = f
  · rcases C.partition G r ⟨vu,uf⟩ with low|up
    · right
      intro i ne
      obtain ⟨xi,ib⟩ := low i (Ne.symm ne)
      exact (C.mem_extended G r _ _).mpr ⟨Nat.lt_of_le_of_lt an.le xi,ib⟩
    exact Or.inl ⟨⟨vu,uf⟩,up⟩
  right
  have low := C.drop_upper G r an vu ue uf
  intro i ne
  apply (C.mem_extended G r _ _).mpr
  refine ⟨Nat.lt_of_not_ge fun h => ne (C.deletion_prefix G r an vu ue h),?_⟩
  by_cases main : i ∈ C.main G r
  · exact Nat.lt_of_le_of_lt ((C.in_main G r i).mp main) (C.xb G r)
  exact (low i (by simp only [graft,if_neg main];exact Ne.symm ne)).2

omit [DecidableEq E] in
theorem exclusive {k : Nat} {u : Tree}
    (h : C.Upper G r u) (g : On G r T (C.extended G r k) u) : u = T := by
  funext i
  apply Classical.byContradiction
  intro ne
  exact Nat.not_lt_of_ge (h i (Ne.symm ne)) ((C.mem_extended G r _ _).mp (g i ne)).2

omit [DecidableEq E] in
theorem disjoint_exchange {k : Nat} {u v : Tree}
    (h : C.Upper G r u) (g : On G r T (C.extended G r k) v)
    (edge : Exchange G r u v) : u = T ∨ v = T := by
  obtain ⟨i,_,same⟩ := edge
  by_cases ib : d b.val ≤ d i.val
  · right
    apply C.exclusive G r _ g
    intro j ne
    by_cases ji : j = i
    · subst j;exact ib
    exact h j fun eq => ne (eq.trans (Subtype.ext (same _ ji)))
  left
  apply C.exclusive G r h (k := k)
  intro j ne
  have ji : j ≠ i := by
    intro eq
    subst j
    exact ib (h i (Ne.symm ne))
  exact g j fun eq => ne ((Subtype.ext (same _ ji)).trans eq)

theorem upper_prefix {s : Nat} (an : C.Anchor G r s) :
    ∃ P : List Tree, P.head? = some Y ∧ P.Nodup ∧ Adjacent (Exchange G r) (P ++ [T]) ∧
      ∀ u, u ∈ P ↔ Fibre G r x f u ∧ C.Upper G r u ∧ u ≠ T := by
  have mt : T ∈ Q := (C.split.order.2.1 T).mpr ⟨(C.vt G r).1,
    fun eq => C.split.neq G r ((C.vt G r).2.symm.trans eq)⟩
  obtain ⟨P,S,eq⟩ := split_point T Q mt
  have ha := C.split.start
  have hz := C.split.finish
  have ord := C.split.order
  rw [eq] at ha hz ord
  obtain ⟨nd,mem,adj⟩ := ord
  have hp : P.head? = some Y := by
    cases P with
    | nil => exact False.elim (C.cut.2.2.1 (Option.some.inj ha))
    | cons => exact ha
  have hs : S.reverse.head? = some q := by
    rw [List.head?_reverse]
    have a := last_of_nonempty_append hz (show (T :: S).head? = some T from rfl)
    cases S with
    | nil => exact False.elim (C.cut.2.2.2.1 (Option.some.inj a).symm)
    | cons => exact a
  obtain ⟨pn,sn,diff⟩ := List.pairwise_append.mp nd
  have pt : ∀ u ∈ P, u ≠ T := fun i mi => diff i mi T (by simp)
  have st : ∀ u ∈ S, u ≠ T := fun i mi e0 => (List.nodup_cons.mp sn).1 (e0 ▸ mi)
  have tr : Frontier.Trip (Exchange G r) Y q (P ++ T :: S) := ⟨ha,hz,adj⟩
  refine ⟨P,hp,pn,(Frontier.prefix_trip tr).adj,?_⟩
  have ap := (adjacent_append_parts _ _ adj).1
  have az : Adjacent (Exchange G r) S := by
    have h := (adjacent_append_parts _ _ adj).2.1
    cases S with
    | nil => trivial
    | cons => exact h.2
  have left : ∀ u ∈ P, Fibre G r x f u ∧ C.Upper G r u := by
    refine walk_carry (fun u => Fibre G r x f u ∧ C.Upper G r u) P Y hp ap ⟨C.vy G r,C.visible_Y G r⟩ ?_
    intro a ma v mv a0 edge
    obtain ⟨vv,ve⟩ := (mem v).mp (List.mem_append_left _ mv)
    rcases C.deletion_arms G r an vv ve with ok|right
    · exact ok
    exact False.elim ((C.disjoint_exchange G r a0.2 right edge).elim (pt a ma) (pt v mv))
  have right : ∀ u ∈ S.reverse, On G r T (C.extended G r s) u := by
    refine walk_carry (On G r T (C.extended G r s)) S.reverse q hs (adjacent_reverse (fun _ _ => exchange_symm G r) _ az) ?_ ?_
    · intro i ne
      obtain ⟨xi,ib⟩ := C.visible_q G r i (Ne.symm ne)
      exact (C.mem_extended G r _ _).mpr ⟨Nat.lt_of_le_of_lt an.le xi,ib⟩
    intro a ma v mv a0 edge
    rw [List.mem_reverse] at ma mv
    obtain ⟨vv,ve⟩ := (mem v).mp (List.mem_append_right _ (List.mem_cons_of_mem T mv))
    rcases C.deletion_arms G r an vv ve with ok|rest
    · exact False.elim ((C.disjoint_exchange G r ok.2 a0 (exchange_symm G r edge)).elim (st v mv) (st a ma))
    exact rest
  intro u
  constructor
  · intro m
    exact ⟨(left u m).1,(left u m).2,pt u m⟩
  · rintro ⟨⟨v,uf⟩,up,ne⟩
    have m := (mem u).mpr ⟨v,fun w => C.split.neq G r (uf.symm.trans w)⟩
    rcases List.mem_append.mp m with a|a
    · exact a
    rcases List.mem_cons.mp a with a|a
    · exact False.elim (ne a)
    exact False.elim (ne (C.exclusive G r up (right u (List.mem_reverse.mpr a))))

end CutFrame
end Knuth
#print axioms Knuth.CutFrame.upper_prefix

