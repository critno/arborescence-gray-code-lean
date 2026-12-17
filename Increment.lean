import Upgrade
set_option autoImplicit false
namespace Knuth.SpineBook
variable {V E : Type} {G : Digraph V E} {r : V} [DecidableEq V]
local notation "Tree" => ParentMap G r
local notation "Head" => {y : V // y ≠ r}
variable (K : SpineBook G r)

/-- At low unmarked labels, truncate the required witness to the low
    interval, even if the original label was free. A highest active low
    coordinate must then carry a marked label. -/
def capAt (s : Nat) : Option Nat → Nat
  | none => s
  | some h => min s h

def increment (m : E → Bool) (s t : Nat) : SpineBook G r :=
  { K with thresh := fun i g => if m g.val then some t else if K.rank i ≤ s then some (capAt s (K.thresh i g)) else K.thresh i g }

omit [DecidableEq V] in
theorem greatest_hit {A : Type} (P : A → Prop) (rank : A → Nat)
    (I : List A) (hit : ∃ i ∈ I, P i) :
    ∃ i ∈ I, P i ∧ ∀ j ∈ I, P j → rank j ≤ rank i := by
  classical
  induction I with
  | nil => simp at hit
  | cons x l ih =>
    by_cases rest : ∃ i ∈ l, P i
    · obtain ⟨i,im,p,top⟩ := ih rest
      by_cases ok : P x ∧ rank i < rank x
      · refine ⟨x,List.mem_cons_self,ok.1,?_⟩
        intro j jm jp
        rcases List.mem_cons.mp jm with eq|m
        · subst j;exact Nat.le_refl _
        exact Nat.le_trans (top j m jp) (Nat.le_of_lt ok.2)
      · refine ⟨i,List.mem_cons_of_mem _ im,p,?_⟩
        intro j jm jp
        rcases List.mem_cons.mp jm with eq|m
        · subst j; exact Nat.le_of_not_lt (fun h => ok ⟨jp,h⟩)
        exact top j m jp
    · obtain ⟨i,m,p⟩ := hit
      have eq := (List.mem_cons.mp m).resolve_right (fun hm => rest ⟨i,hm,p⟩)
      subst i
      refine ⟨x,List.mem_cons_self,p,?_⟩
      intro j jm jp
      have eq := (List.mem_cons.mp jm).resolve_right (fun hm => rest ⟨j,hm,jp⟩)
      subst j;exact Nat.le_refl _

omit [DecidableEq V] in
theorem increment_raised {I : List Head} {m : E → Bool} {s t : Nat} {a : Tree}
    (ha : (K.increment m s t).Legal I a) : (K.raised m t).Legal I a := by
  intro i ne
  obtain ⟨im,h⟩ := ha i ne
  refine ⟨im,?_⟩
  intro k eq
  by_cases tag : m (a i).val = true
  · exact h k (by simpa only [increment,raised,if_pos tag] using eq)
  by_cases lo : K.rank i ≤ s
  · have e : K.thresh i (a i) = some k := by simpa only [raised,if_neg tag] using eq
    obtain ⟨j,ij,le,jn⟩ := h (min s k) (by simp only [increment,if_neg tag,if_pos lo,e,capAt])
    exact ⟨j,ij,Nat.le_trans le (Nat.min_le_right s k),jn⟩
  exact h k (by simpa only [increment,raised,if_neg tag,if_neg lo] using eq)

omit [DecidableEq V] in
theorem increment_rule {I : List Head} {m : E → Bool} {s t : Nat}
    (ok : K.Eligible I s m) (inj : ∀ i ∈ I, ∀ j ∈ I, K.rank i = K.rank j → i = j)
    (a : Tree) :
    (K.increment m s t).Legal I a ∧ K.Active a s ↔
      (K.raised m t).Legal I a ∧ ¬K.Legal I a := by
  classical
  constructor
  · rintro ⟨inc,hit⟩
    have raised := K.increment_raised inc
    refine ⟨raised,?_⟩
    have m0 : ∃ i ∈ I, K.rank i ≤ s ∧ a i ≠ K.base i := by
      obtain ⟨i,il,ne⟩ := hit
      exact ⟨i,(inc i ne).1,il,ne⟩
    obtain ⟨i,im,⟨lo,ne⟩,great⟩ := greatest_hit _ K.rank I m0
    have no : ¬K.Later a i s := by
      rintro ⟨j,ij,jl,jn⟩
      exact Nat.not_le_of_gt ij (great j (inc j jn).1 ⟨jl,jn⟩)
    have tag : m (a i).val = true := by
      apply Classical.byContradiction
      intro un
      have cap : capAt s (K.thresh i (a i)) ≤ s := by
        cases e : K.thresh i (a i) with
        | none => exact Nat.le_refl _
        | some h => exact Nat.min_le_left _ _
      obtain ⟨j,ij,jh,jn⟩ := (inc i ne).2 (capAt s (K.thresh i (a i)))
        (by simp only [increment,if_neg un,if_pos lo])
      exact no ⟨j,ij,Nat.le_trans jh cap,jn⟩
    intro good
    exact no ((good i ne).2 s (ok i im _ tag).2)
  · rintro ⟨ha,ill⟩
    obtain ⟨i,bad⟩ := K.illegal_fault (I := I) (fun j ne => (ha j ne).1) ill
    obtain ⟨tag,lo,no,_⟩ := K.fault_description ok ha bad
    refine ⟨?_,i,lo,bad.1⟩
    intro j ne
    obtain ⟨jm,v⟩ := ha j ne
    refine ⟨jm,?_⟩
    intro k eq
    by_cases mark : m (a j).val = true
    · exact v k (by simpa only [raised,increment,if_pos mark] using eq)
    by_cases low : K.rank j ≤ s
    · have neq : j ≠ i := by intro e;subst j;exact mark tag
      have diff : K.rank j ≠ K.rank i := fun h => neq (inj j jm i (ha i bad.1).1 h)
      have ji : K.rank j < K.rank i := by
        apply Nat.lt_of_not_ge
        intro ge
        exact no ⟨j,by omega,low,ne⟩
      have h : capAt s (K.thresh j (a j)) = k :=
        Option.some.inj (by simpa only [increment,if_neg mark,if_pos low] using eq)
      cases te : K.thresh j (a j) with
      | none =>
        rw [te,capAt] at h
        exact ⟨i,ji,h ▸ lo,bad.1⟩
      | some t' =>
        rw [te,capAt] at h
        by_cases small : s ≤ t'
        · rw [Nat.min_eq_left small] at h
          exact ⟨i,ji,h ▸ lo,bad.1⟩
        rw [Nat.min_eq_right (Nat.le_of_not_ge small)] at h
        exact v k (by simp only [raised,if_neg mark,te,h])
    exact v k (by simpa only [raised,increment,if_neg mark,if_neg low] using eq)

omit [DecidableEq V] in
theorem high_iff {I J : List Head} {a : Tree} {s : Nat}
    (low : ∀ i ∈ I, K.rank i ≤ s) (high : ∀ j ∈ J, s < K.rank j) :
    K.Legal J a ↔ K.Legal (I ++ J) a ∧ ¬K.Active a s := by
  constructor
  · intro h
    refine ⟨K.weaken h (fun _ m => List.mem_append_right I m),?_⟩
    rintro ⟨i,il,ne⟩
    exact Nat.not_le_of_gt (high i (h i ne).1) il
  · rintro ⟨h,notact⟩ i ne
    exact ⟨(List.mem_append.mp (h i ne).1).resolve_left (fun im => notact ⟨i,low i im,ne⟩),
      (h i ne).2⟩

omit [DecidableEq V] in
theorem order_transport (D : SpineBook G r) {I : List Head} {L : List Tree}
    (base : D.base = K.base) (rank : D.rank = K.rank)
    (th : ∀ i ∈ I, D.thresh i = K.thresh i)
    (old : K.Order I L) : D.Order I L := by
  have eq : ∀ a, D.Legal I a ↔ K.Legal I a := by
    intro a
    simp only [Legal,base,rank]
    constructor
    · intro h i ne
      obtain ⟨m,d⟩ := h i ne
      rw [th i m] at d
      exact ⟨m,d⟩
    · intro h i ne
      obtain ⟨m,d⟩ := h i ne
      exact ⟨m,by rw [th i m];exact d⟩
  exact ⟨by rw [base];exact old.hd,old.nd,old.adj,fun a => (old.mem a).trans (eq a).symm,
    by simp only [Active,base,rank];exact old.mono⟩

end Knuth.SpineBook
#print axioms Knuth.SpineBook.increment_rule
#print axioms Knuth.SpineBook.order_transport

