import PathOverlay
import TwinStart
set_option autoImplicit false
namespace Knuth
variable {V E : Type} (G : Digraph V E) (r : V) [DecidableEq V] [DecidableEq E]
local notation "Tree" => ParentMap G r
local notation "Head" => {y : V // y ≠ r}


/-- A least counterexample together with a genuine Hamilton ordering after
    deletion of an extra root arc. Nothing is assumed about seams. -/
structure FailureSplit (vs : List V) (n : Nat) (p : List E) (x : Head)
    (e f : {d : E // G.head d = x.val}) (Q : List Tree) (Y q : Tree) : Prop where
  fail : ReducedFailure G r vs n p
  root : G.tail e.val = r
  extra : e.val ∉ p
  order : DeletionOrder G r x e Q
  start : Q.head? = some Y
  finish : Q.getLast? = some q
  path : Extends G r Y p
  first : Y x = f
  last : q x = f

def RowCut (x : Head) (f : {d : E // G.head d = x.val}) (T Y q : Tree) : Prop :=
  Valid G r T ∧ T x = f ∧ T ≠ Y ∧ q ≠ T ∧ ¬RowBypass G r x f T Y q

variable {vs : List V} {n : Nat} {p : List E} {x : {y : V // y ≠ r}}
variable {e f : {d : E // G.head d = x.val}} {Q : List (ParentMap G r)} {Y q : ParentMap G r}

theorem split_at_root (C : ReducedFailure G r vs n p) (he : G.tail e.val = r)
    (extra : e.val ∉ p) :
    ∃ f Q Y q, FailureSplit G r vs n p x e f Q Y q := by
  obtain ⟨Y,l,sel,base⟩ := order_at_extra G r C x e he extra
  let q := (Y::l).getLast (by simp)
  have tl : (Y::l).getLast? = some q := List.getLast?_eq_getLast (by simp)
  exact ⟨Y x,Y::l,Y,q,C,he,extra,base,rfl,tl,sel,rfl,
    (fixed_root_choice G r C x e he Y l sel base q tl).symm⟩

omit [DecidableEq V] [DecidableEq E] in
theorem first_mem {A : Type} {l : List A} {a : A} (h : l.head? = some a) : a ∈ l := by
  obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp h
  exact List.mem_cons_self

namespace FailureSplit

variable (B : FailureSplit G r vs n p x e f Q Y q)
include B

omit [DecidableEq E] in
theorem valid_first : Valid G r Y :=
  ((B.order.2.1 Y).mp (first_mem B.start)).1

omit [DecidableEq E] in
theorem valid_last : Valid G r q :=
  ((B.order.2.1 q).mp (List.mem_of_getLast? B.finish)).1

omit [DecidableEq E] in
theorem neq : f ≠ e := by
  rw [← B.first]
  exact ((B.order.2.1 Y).mp (first_mem B.start)).2

omit [DecidableEq E] in
theorem contains (t : Tree) (ht : Valid G r t) (tf : t x = f) : t ∈ Q :=
  (B.order.2.1 t).mpr ⟨ht,fun eq => B.neq G r (tf.symm.trans eq)⟩

theorem any_path (t : Tree) (ht : Extends G r t p) : t x = f :=
  (selected_agrees G r ht B.path x (root_inside G r B.fail x e B.root)).trans B.first

theorem auxiliary (g : {d : E // G.head d = x.val}) (ne : g ≠ e) :
    SolvesA (auxGraph G r (G.tail g.val)) x.val ∧
    ∃ b, Valid (auxGraph G r (G.tail g.val)) x.val b := by
  have base := B.order
  obtain ⟨l,eq⟩ := List.head?_eq_some_iff.mp B.start
  rw [eq] at base
  exact ⟨aux_smaller G r vs n B.fail.nd B.fail.cover B.fail.bound B.fail.smaller x e B.root
      (G.tail g.val) Y (B.valid_first G r) (fun h => B.neq G r (B.first.symm.trans h)),
    forced_aux_live G r B.fail x e g B.root ne Y l B.path base⟩

theorem seam : ∃ X, Seam G r x e f X := by
  obtain ⟨sol,live⟩ := B.auxiliary G r f (B.neq G r)
  exact seam_exists G r x e f B.root sol live Y (B.valid_first G r) B.first

theorem no_front (U X : Tree) (sel : Extends G r U p) (s : Seam G r x e f X) :
    ¬ Front G r x f Q false U X :=
  all_starts_blocked G r B.fail x e f B.root (B.neq G r) Q B.order U X sel s

theorem no_splice (U X : Tree) (sel : Extends G r U p) (s : Seam G r x e f X) :
    ¬ Twins.Spliced (Exchange G r) (rowFlag G r x f) Q (false,U) (true,X) := by
  rintro ⟨l,h,nd,cov⟩
  exact B.no_front G r U X sel s ⟨l,h.start,h.finish,h.adj,nd,cov⟩

theorem no_splice_rev (U X : Tree) (sel : Extends G r U p) (s : Seam G r x e f X) :
    ¬ Twins.Spliced (Exchange G r) (rowFlag G r x f) Q (true,U) (false,X) := by
  rintro ⟨l,h,nd,cov⟩
  exact B.no_front G r U X sel s (switch_front (rowFlag G r x f) (Exchange G r) Q U X
    ((rowFlag_iff G r x f U).mpr (B.any_path G r U sel)) ((rowFlag_iff G r x f X).mpr s.2.1)
    true false l h.start h.finish h.adj nd cov)

theorem seam_different (X : Tree) (s : Seam G r x e f X) : X ≠ Y := by
  intro eq
  obtain ⟨b,front,_,same⟩ := free_start_front G r vs B.fail.nd B.fail.cover x e f (B.neq G r)
    Q B.order Y q X B.start B.finish B.last s.1 s.2.1
  rw [same eq.symm] at front
  exact B.no_front G r Y X B.path s front

theorem row_trip (a b : Tree) (ha : Valid G r a) (hb : Valid G r b) (ax : a x = f) (bx : b x = f) :
    ∃ walk, Frontier.Trip (Exchange G r) a b walk ∧
      ∀ t ∈ walk, t ∈ Q ∧ rowFlag G r x f t = true := by
  obtain ⟨w,hd,tl,adj,mem⟩ := row_walk_exists G r vs B.fail.nd B.fail.cover x f a b ha hb ax bx
  exact ⟨w,⟨hd,tl,adj⟩,fun t ht => ⟨B.contains G r t (mem t ht).1 (mem t ht).2,
    (rowFlag_iff G r x f t).mpr (mem t ht).2⟩⟩

theorem cut_not_path (m : Head) (xm : x ≠ m) (term : Terminal G r p m.val)
    (T : Tree) (cut : RowCut G r x f T Y q) : ¬Extends G r T p := by
  intro sel
  obtain ⟨ht,tf,ty,qt,sep⟩ := cut
  exact sep (terminal_bypass G r vs B.fail.nd B.fail.cover B.fail.reduced x f T ht tf m xm
    term sel Y q (B.valid_first G r) (B.valid_last G r) B.first B.last (Ne.symm ty) qt)

/-- In a multiple-run obstruction, a seam in the first run forces a real
    cut vertex in the f-row exchange graph, and the last tree is not an
    allowed start. The compressed routing theorem is applied to the
    deletion ordering itself, not to a hypothesized abstraction. -/
theorem multiple_cut (X : Tree) (seamX : Seam G r x e f X)
    (S tail : List Tree) (first : Tree) (parts : Q = S ++ tail) (sx : X ∈ S)
    (sr : ∀ t ∈ S, t x = f) (th : tail.head? = some first) (sf : first x ≠ f) :
    ¬Extends G r q p ∧
      ∃ T left right, S = left ++ [T] ++ right ∧ X ∈ left ++ [T] ∧
        RowCut G r x f T Y q ∧
        ∀ u ∈ right, ¬RowBypass G r x f T Y u := by
  classical
  subst Q
  have sh : S.head? = some Y := by
    have h := B.start
    cases S with
    | nil => contradiction
    | cons a _ => exact h
  have tq : tail.getLast? = some q := by
    have h := B.finish
    cases tail with
    | nil => cases th
    | cons a l =>
      rw [List.getLast?_append,List.getLast?_eq_getLast (by simp : a :: l ≠ [])] at h
      rw [List.getLast?_eq_getLast (by simp)]
      exact h
  have sr' : ∀ t ∈ S, rowFlag G r x f t = true :=
    fun t ht => (rowFlag_iff G r x f t).mpr (sr t ht)
  have sf' : rowFlag G r x f first = false := by
    cases h : rowFlag G r x f first
    · rfl
    · exact False.elim (sf ((rowFlag_iff G r x f first).mp h))
  have rq := (rowFlag_iff G r x f q).mpr B.last
  have splice := Twins.last_start_splice (Exchange G r) (fun _ _ => exchange_symm G r)
    (rowFlag G r x f) S tail Y X first q sh sx sr' th sf' tq rq B.order.2.2 B.order.1 false true
  refine ⟨fun sel => B.no_splice G r q X sel seamX splice,?_⟩
  rcases Twins.splice_or_separator_all (Exchange G r) (fun _ _ => exchange_symm G r)
      (rowFlag G r x f) S tail Y X first q sh sx (B.seam_different G r X seamX) sr' th sf' tq rq
      B.order.2.2 B.order.1 with sp | ⟨T,left,right,eq,lx,ty,kill⟩
  · exact False.elim (B.no_splice G r Y X B.path seamX (sp false true))
  have ts : T ∈ S := by rw [eq]; simp
  have ht := ((B.order.2.1 T).mp (List.mem_append_left tail ts)).1
  have qt : q ≠ T := Ne.symm ((List.pairwise_append.mp B.order.1).2.2 T ts q (List.mem_of_getLast? tq))
  have sep : ∀ u, u = q ∨ u ∈ right → ¬RowBypass G r x f T Y u := by
    rintro u hu ⟨walk,h1,h2,h3,wm⟩
    have mem := kill u hu walk ⟨h1,h2,h3⟩ (fun z hz =>
      ⟨B.contains G r z (wm z hz).1 (wm z hz).2.1,(rowFlag_iff G r x f z).mpr (wm z hz).2.1⟩)
    exact (wm T mem).2.2 rfl
  exact ⟨T,left,right,eq,lx,⟨ht,sr T ts,ty,qt,sep q (Or.inl rfl)⟩,fun u hu => sep u (Or.inr hu)⟩

end FailureSplit
end Knuth
#print axioms Knuth.split_at_root
#print axioms Knuth.FailureSplit.seam
#print axioms Knuth.FailureSplit.seam_different
#print axioms Knuth.FailureSplit.cut_not_path
#print axioms Knuth.FailureSplit.multiple_cut

