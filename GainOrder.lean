import Rotated
set_option autoImplicit false
namespace Knuth.SpineBook
variable {V E : Type} {G : Digraph V E} {r : V} [DecidableEq V]
local notation "Tree" => ParentMap G r
local notation "Head" => {y : V // y ≠ r}
variable (K : SpineBook G r)

namespace Gate
variable {K : SpineBook G r} {I : List {y : V // y ≠ r}} {x : {y : V // y ≠ r}}
variable {e : {g : E // G.head g = x.val}} {s t : Nat}
variable (J : K.Gate I x e s t)
include J
local notation "pivot" => K.pivot x e

variable {m : E → Bool}
local notation "shift" => K.shifted x e m s t
local notation "rot" => K.rotRank s t


theorem to_increment {a : Tree} (st : s < t) (ok : K.Eligible I s m)
    (good : (shift).Legal I a) : (K.increment m s t).Legal I a := by
  have frozen := Gate.frozen good
  have xchanged : a x ≠ K.base x := fun eq => J.diff (frozen.symm.trans eq)
  intro i ne
  by_cases ix : i = x
  · subst i
    refine ⟨J.mem,?_⟩
    intro h ht
    have un : m (a x).val ≠ true := by
      intro h0
      have := (ok x J.mem _ h0).1
      rw [J.top] at this;omega
    rw [frozen] at un
    simp only [increment,if_neg un,J.top,if_neg (Nat.not_le_of_gt st),frozen,J.free] at ht
    contradiction
  have neq : a i ≠ pivot i := fun eq => ne (eq.trans (replace_away G r _ _ _ _ ix))
  obtain ⟨im,res⟩ := good i neq
  refine ⟨im,?_⟩
  intro h eq
  by_cases tag : m (a i).val = true
  · have lo := (ok i im _ tag).1
    have th : t = h := Option.some.inj (by simpa only [increment,if_pos tag] using eq)
    exact ⟨x,by change K.rank i < K.rank x;rw [J.top];omega,by change K.rank x ≤ h;rw [J.top];omega,xchanged⟩
  by_cases il : K.rank i ≤ s
  · have cap : capAt s (K.thresh i (a i)) = h := Option.some.inj
      (by simpa only [increment,if_neg tag,if_pos il] using eq)
    obtain ⟨j,ij,jh,jn⟩ := res (t+h) (by simp only [shifted,if_neg ix,if_pos il,if_neg tag,cap])
    have bound := (J.range j (good j jn).1).2
    change rot i < rot j at ij
    change rot j ≤ t+h at jh
    have jl : K.rank j ≤ s := by
      apply Nat.le_of_not_gt
      intro hi
      simp only [rotRank,if_pos il,if_neg (Nat.not_le_of_gt hi)] at ij
      omega
    have jx : j ≠ x := by intro e0;subst j;rw [J.top] at jl;omega
    simp only [rotRank,if_pos il,if_pos jl] at ij jh
    exact ⟨j,by change K.rank i < K.rank j;omega,by change K.rank j ≤ h;omega,
      fun e0 => jn (e0.trans (replace_away G r _ _ _ _ jx).symm)⟩
  have th : K.thresh i (a i) = some h := by
    simpa only [increment,if_neg tag,if_neg il] using eq
  rcases Nat.lt_or_ge h t with ht|th'
  · obtain ⟨j,ij,jh,jn⟩ := res h (by
      simp only [shifted,if_neg ix,if_neg il,th,Option.getD_some,if_pos ht])
    change rot i < rot j at ij
    change rot j ≤ h at jh
    have jl : ¬K.rank j ≤ s := by
      intro lo;simp only [rotRank,if_pos lo] at jh;omega
    simp only [rotRank,if_neg il,if_neg jl] at ij jh
    have jx : j ≠ x := by intro e0;subst j;rw [J.top] at jh;omega
    exact ⟨j,ij,jh,fun eq0 => jn (eq0.trans (replace_away G r _ _ _ _ jx).symm)⟩
  · have ri := (J.range i im).2
    have nd : K.rank i ≠ K.rank x := fun h0 => ix (J.inj _ im _ J.mem h0)
    rw [J.top] at nd
    exact ⟨x,by change K.rank i < K.rank x;rw [J.top];omega,
      by change K.rank x ≤ h;rw [J.top];omega,xchanged⟩

theorem of_gain {a : Tree} (st : s < t) (ok : K.Eligible I s m)
    (gain : K.Gain I m t a) : (shift).Legal I a := by
  have core : K.Core I m t a := ⟨gain.1,fun eq => gain.2 (eq ▸ K.legal_base I)⟩
  have frozen := J.terminal core
  obtain ⟨inc,active⟩ := (K.increment_rule ok J.inj a).mpr gain
  intro i ne
  have ix : i ≠ x := by
    intro eq;subst i
    exact ne (frozen.trans (replace_at G r _ _ _).symm)
  have ai : a i ≠ K.base i := fun eq => ne (eq.trans (replace_away G r _ _ _ _ ix).symm)
  obtain ⟨im,res⟩ := inc i ai
  refine ⟨im,?_⟩
  intro h eq
  by_cases il : K.rank i ≤ s
  · by_cases tag : m (a i).val = true
    · simp [shifted,ix,il,tag] at eq
    have cap : t + capAt s (K.thresh i (a i)) = h := Option.some.inj
      (by simpa only [shifted,if_neg ix,if_pos il,if_neg tag] using eq)
    obtain ⟨j,ij,jh,jn⟩ := res (capAt s (K.thresh i (a i)))
      (by simp only [increment,if_neg tag,if_pos il])
    change K.rank i < K.rank j at ij
    change K.rank j ≤ capAt s (K.thresh i (a i)) at jh
    have jl : K.rank j ≤ s := by
      apply Nat.le_trans jh
      cases K.thresh i (a i) with
      | none => exact Nat.le_refl _
      | some => exact Nat.min_le_left _ _
    have jx : j ≠ x := by intro e0;subst j;rw [J.top] at jl;omega
    refine ⟨j,?_,?_,fun eq0 => jn (eq0.trans (replace_away G r _ _ _ _ jx))⟩
    · simp only [shifted,rotRank,if_pos il,if_pos jl];omega
    · simp only [shifted,rotRank,if_pos jl];omega
  have tag : m (a i).val ≠ true := fun hi => il (ok i im _ hi).1
  obtain ⟨k,th⟩ := J.high_finite im ix ai
  rcases Nat.lt_or_ge k t with kt|tk
  · have kh : k = h := Option.some.inj
      (by simpa only [shifted,if_neg ix,if_neg il,th,Option.getD_some,if_pos kt] using eq)
    obtain ⟨j,ij,jh,jn⟩ := res k (by simp only [increment,if_neg tag,if_neg il,th])
    change K.rank i < K.rank j at ij
    change K.rank j ≤ k at jh
    have jl : ¬K.rank j ≤ s := by omega
    have jx : j ≠ x := by intro e0;subst j;rw [J.top] at jh;omega
    refine ⟨j,?_,?_,fun eq0 => jn (eq0.trans (replace_away G r _ _ _ _ jx))⟩
    · simp only [shifted,rotRank,if_neg il,if_neg jl];omega
    · simp only [shifted,rotRank,if_neg jl];omega
  · have cap : t+s = h := Option.some.inj (by
      simpa only [shifted,if_neg ix,if_neg il,th,Option.getD_some,if_neg (Nat.not_lt_of_ge tk)] using eq)
    obtain ⟨j,jl,jn⟩ := active
    have jx : j ≠ x := by intro e0;subst j;rw [J.top] at jl;omega
    have jp := (J.range j (inc j jn).1).1
    have ri := (J.range i im).2
    refine ⟨j,?_,?_,fun eq0 => jn (eq0.trans (replace_away G r _ _ _ _ jx))⟩
    · simp only [shifted,rotRank,if_neg il,if_pos jl];omega
    · simp only [shifted,rotRank,if_pos jl];omega


/-- The extra layer always has a listing after a single copy of the
    ordinary pivot. If it is empty the listing is just the pivot. -/
theorem gain_order (ok : K.Eligible I s m) :
    ∃ L, Starts (Exchange G r) (fun a => a = pivot ∨ K.Gain I m t a) pivot L := by
  rcases Nat.eq_or_lt_of_le J.bound with sq|st
  · have empty : ∀ a, ¬ K.Gain I m t a := by
      rintro a ⟨v,ill⟩
      obtain ⟨i,bad⟩ := K.illegal_fault (I := I) (fun j ne => (v j ne).1) ill
      obtain ⟨_,_,no,yes⟩ := K.fault_description ok v bad
      exact no (sq.symm ▸ yes)
    exact ⟨[pivot],rfl,by simp,by trivial,fun a => by simp [empty a]⟩
  obtain ⟨L,o⟩ := J.shifted_order m
  refine ⟨L,o.hd,o.nd,o.adj,?_⟩
  intro a
  rw [o.mem]
  constructor
  · intro v
    by_cases ne : a = pivot
    · exact Or.inl ne
    exact Or.inr ((K.increment_rule ok J.inj a).mp
      ⟨J.to_increment st ok v,Gate.active_low v ne⟩)
  · rintro (eq|g)
    · subst a;exact (shift).legal_base I
    · exact J.of_gain st ok g

end Gate
end Knuth.SpineBook
#print axioms Knuth.SpineBook.Gate.gain_order

