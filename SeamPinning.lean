import FirstRun
set_option autoImplicit false
namespace Knuth
variable {V E : Type} (G : Digraph V E) (r : V) [DecidableEq V] [DecidableEq E]
local notation "Tree" => ParentMap G r
local notation "Head" => {y : V // y ≠ r}


/- In a row tree, every ancestor of a frozen vertex is on the selected
   root walk, regardless of how that walk was found. -/
omit [DecidableEq V] [DecidableEq E] in
theorem on_selected_walk (t : Tree) (k : Head) {m : V} {l : List E}
    (w : Walk G r m l) (sel : Extends G r t l)
    (below : Below G r t k.val m) : k.val ∈ l.map G.head := by
  apply Classical.byContradiction
  intro no
  exact avoid_below_absurd G r t k below
    (avoid_along_walk G r t k w .root sel
      (fun d hm eq => no (List.mem_map.mpr ⟨d,hm,eq⟩)))

omit [DecidableEq V] [DecidableEq E] in
theorem walk_to_frozen (t : Tree) (x : Head) (f : {d : E // G.head d = x.val})
    (tx : t x = f) {l : List E} (w : Walk G r (G.tail f.val) l) (sel : Extends G r t l) :
    Walk G r x.val (l ++ [f.val]) ∧ Extends G r t (l ++ [f.val]) := by
  refine ⟨?_,?_⟩
  · have step : Walk G (G.tail f.val) (G.head f.val) [f.val] := .cons _ (.nil _)
    simpa only [f.property] using walk_append G w step
  · intro d hd
    rcases List.mem_append.mp hd with m|m
    · exact sel d m
    obtain rfl := List.mem_singleton.mp m
    exact ⟨x,congrArg Subtype.val tx⟩

variable {vs : List V} {n : Nat} {p : List E} {x : {y : V // y ≠ r}}
variable {e f : {d : E // G.head d = x.val}} {Q : List (ParentMap G r)} {Y q : ParentMap G r}
namespace FailureSplit
variable (B : FailureSplit G r vs n p x e f Q Y q)
include B

/-- If all possible joins retain a prescribed initial path to x, then the
    same path is forced throughout the entire f fibre. -/
theorem seam_prefix_forced (pre : List E) (wp : Walk G r x.val pre)
    (pin : ∀ X, Seam G r x e f X → Extends G r X pre)
    (t : Tree) (ht : Valid G r t) (tf : t x = f) : Extends G r t pre := by
  obtain ⟨l,w,sel,nd⟩ := selected_root_path G r t ht (G.tail f.val)
  obtain ⟨sol,live⟩ := B.auxiliary G r f (B.neq G r)
  obtain ⟨X,s,keep⟩ := seam_choose G r x e f B.root sol live t tf l w nd sel
  obtain ⟨wx,sx⟩ := walk_to_frozen G r X x f s.2.1 w keep
  obtain ⟨_,st⟩ := walk_to_frozen G r t x f tf w sel
  have pref := pin X s
  apply selected_by_agreement G r pref
  intro k km
  exact selected_agrees G r st sx k (on_selected_walk G r X k wx sx
    (path_heads_above G r X wp pref k km))

omit [DecidableEq E] in
theorem reverse_if_allowed (sel : Extends G r q p) :
    FailureSplit G r vs n p x e f Q.reverse q Y := by
  have base : DeletionOrder G r x e Q.reverse :=
    ⟨List.pairwise_reverse.mpr (B.order.1.imp fun h => Ne.symm h),
      fun a => List.mem_reverse.trans (B.order.2.1 a),
      adjacent_reverse (fun _ _ => exchange_symm G r) _ B.order.2.2⟩
  exact ⟨B.fail,B.root,B.extra,base,by rw [List.head?_reverse,B.finish],
    by rw [List.getLast?_reverse,B.start],sel,B.last,B.first⟩

theorem endpoints_distinct : q ≠ Y := by
  intro eq
  obtain ⟨X,s⟩ := B.seam G r
  have xy := B.seam_different G r X s
  have xm := B.contains G r X s.1 s.2.1
  obtain ⟨l,h⟩ := List.head?_eq_some_iff.mp B.start
  have nd := B.order.1
  have tl := B.finish
  rw [h] at xm nd tl
  cases l with
  | nil => exact xy (List.mem_singleton.mp xm)
  | cons a l =>
    rw [List.getLast?_cons_cons,eq] at tl
    exact (List.nodup_cons.mp nd).1 (List.mem_of_getLast? tl)

theorem seam_off_last (X : Tree) (s : Seam G r x e f X)
    (sel : Extends G r q p) : X ≠ q :=
  (B.reverse_if_allowed G r sel).seam_different G r X s

theorem row_as_start (term : Walk G r x.val p)
    (S : List Tree) (run : FirstRun G r x f Q S)
    (inside : ∀ X, Seam G r x e f X → X ∈ S)
    (y : Head) (off : y.val ∉ p.map G.head) :
    (∀ t, Valid G r t → t x = f → Extends G r t p) ∧ S = Q := by
  have pin := fun X s => (B.off_path_forces_seam G r S run X s (inside X s) y off).1
  have all := B.seam_prefix_forced G r p term pin
  refine ⟨all,?_⟩
  rcases run.rest with e0 | ⟨tail,a,e0,h0,s0⟩
  · exact e0
  obtain ⟨X,s⟩ := B.seam G r
  exact False.elim ((B.multiple_cut G r X s S tail a e0 (inside X s) run.rows h0 s0).1
    (all q (B.valid_last G r) B.last))

theorem row_all_three (all : ∀ t, Valid G r t → t x = f → Extends G r t p)
    (rows : ∀ t ∈ Q, t x = f) (X : Tree) (s : Seam G r x e f X) :
    Q = [Y,X,q] := by
  have sq := all q (B.valid_last G r) B.last
  have rev := B.reverse_if_allowed G r sq
  have nx := B.seam_off_last G r X s sq
  have xm := B.contains G r X s.1 s.2.1
  have xn := B.seam_different G r X s
  have next : ∀ {R : List Tree} {U Z : Tree},
      FailureSplit G r vs n p x e f R U Z →
      (∀ t ∈ R, t x = f) → X ∈ R → X ≠ U → ∃ l, R = U::X::l := by
    intro R U Z split rr rm nu
    obtain ⟨tail,eq⟩ := List.head?_eq_some_iff.mp split.start
    subst R
    cases tail with
    | nil => exact False.elim (nu (List.mem_singleton.mp rm))
    | cons N l =>
      have mn : N ∈ U::N::l := by simp
      have vn := ((split.order.2.1 N).mp mn).1
      have en := split.unique_allowed_neighbour G r _ ⟨rr,Or.inl rfl⟩ X s rm N vn
        (all N vn (rr N mn)) split.order.2.2.1
      exact ⟨l,by rw [en]⟩
  obtain ⟨l,hl⟩ := next B rows xm xn
  obtain ⟨u,hu⟩ := next rev (fun t ht => rows t (List.mem_reverse.mp ht)) (List.mem_reverse.mpr xm) nx
  have nd := B.order.1
  rw [hl] at nd hu ⊢
  have fresh := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1
  cases l with
  | nil =>
    have e0 : X = q := (List.cons.inj hu).1
    exact False.elim (nx e0)
  | cons a tail =>
    cases tail with
    | nil =>
      have e0 : a = q := (List.cons.inj hu).1
      rw [e0]
    | cons b tail =>
      have eq : (a::b::tail).reverse ++ [X,Y] = q::X::u := by
        simpa only [List.reverse_cons,List.append_assoc] using hu
      have main : ∃ c d w, (a::b::tail).reverse = c::d::w := by
        generalize he : (a::b::tail).reverse = k
        have len := congrArg List.length he
        simp at len
        cases k with
        | nil => simp at len
        | cons c w =>
          cases w with
          | nil => simp at len
          | cons d w => exact ⟨c,d,w,rfl⟩
      obtain ⟨c,d,w,m⟩ := main
      apply False.elim
      apply fresh
      apply List.mem_reverse.mp
      rw [m] at eq ⊢
      have de : d = X := (List.cons.inj (List.cons.inj eq).2).1
      rw [de]
      simp

end FailureSplit
end Knuth
#print axioms Knuth.FailureSplit.seam_prefix_forced
#print axioms Knuth.FailureSplit.row_as_start
#print axioms Knuth.FailureSplit.row_all_three

