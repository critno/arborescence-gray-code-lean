import Third
import Restricted
set_option autoImplicit false
namespace Knuth
variable {V E : Type} (G : Digraph V E) (r : V) [DecidableEq V] [DecidableEq E]
local notation "Tree" => ParentMap G r
local notation "Head" => {y : V // y ≠ r}


variable {vs : List V} {n : Nat} {p : List E} {x : {y : V // y ≠ r}}
variable {e f : {d : E // G.head d = x.val}} {Q : List (ParentMap G r)} {Y q T : ParentMap G r}
variable {b : {y : V // y ≠ r}}
namespace CutFrame
variable (C : CutFrame G r vs n p x e f Q Y q T b)
include C
local notation "d" => C.rank G r
local notation "dT" => validDepth G r T (And.left (C.vt G r))


/-- The initial arm may be extended backwards to the attachment of B.
    k=t gives just U; k=s includes the entire movable deletion prefix. -/
noncomputable def extended (k : Nat) := C.coord G r k (d b.val - 1)
noncomputable def ulevel (k : Nat) (v : V) :=
  if d v < d b.val then d v - k else 0
noncomputable def ubook (k : Nat) := Layer.restricted T (C.ulevel G r k)
  (fun a => decide (a ≠ e.val))

omit [DecidableEq E] in
theorem mem_extended (k : Nat) (i : Head) :
    i ∈ C.extended G r k ↔ k < d i.val ∧ d i.val < d b.val := by
  rw [extended,C.mem_coord G r]
  have := C.positive G r b
  omega

theorem u_layer {s k : Nat} (an : C.Anchor G r s) (sk : s ≤ k) :
    Layer G r T (C.extended G r k) (C.ulevel G r k) := by
  refine ⟨(C.vt G r).1,?_,?_,?_,?_⟩
  · simp [ulevel,C.root G r]
  · intro i mi j mj eq
    obtain ⟨ki,ib⟩ := (C.mem_extended G r _ _).mp mi
    obtain ⟨kj,jb⟩ := (C.mem_extended G r _ _).mp mj
    simp only [ulevel,if_pos ib,if_pos jb] at eq
    exact Subtype.ext (C.inj G r (by omega))
  · intro i mi
    obtain ⟨ki,ib⟩ := (C.mem_extended G r _ _).mp mi
    have := C.pred G r i
    rw [C.before G r ib]
    simp only [ulevel,if_pos ib,if_pos (show d (G.tail (Y i).val) < d b.val by omega)]
    omega
  · intro i mi
    rw [C.mem_extended G r] at mi
    by_cases ib : d i.val < d b.val
    · have := C.pred G r i
      rw [C.before G r ib]
      simp only [ulevel,if_pos ib,if_pos (show d (G.tail (Y i).val) < d b.val by omega)]
      omega
    rcases an.atB i (Nat.le_of_not_gt ib) with off|off
    · simp only [ulevel,if_neg ib,if_neg (Nat.not_lt_of_ge off)]
    · simp only [ulevel,if_neg ib,off];split <;> omega

theorem u_rise {s k : Nat} (an : C.Anchor G r s) (sk : s ≤ k)
    {i : Head} (im : i ∈ C.extended G r k) (g : {g : E // G.head g = i.val})
    (ne : g ≠ T i) (ok : g.val ≠ e.val) : d i.val < d (G.tail g.val) := by
  obtain ⟨ki,ib⟩ := (C.mem_extended G r _ _).mp im
  rcases Nat.lt_or_ge (d x.val) (d i.val) with xi|ix
  · exact C.u_back G r ⟨xi,ib⟩ g ne
  by_cases eq : i = x
  · subst i
    exact (C.third_upper G r an g (fun e0 => ok (congrArg Subtype.val e0))
      (fun f0 => ne (f0.trans (C.vt G r).2.symm))).2.1
  have neq : d i.val ≠ d (G.tail g.val) := fun e0 =>
    (reduced_ne G r C.split.fail.reduced g.val).2 (g.property.trans (C.inj G r e0))
  rcases C.main_nondefault G r an ix eq g ne with ⟨h,_⟩|⟨h,_⟩ <;> omega

theorem u_legal {s k : Nat} (an : C.Anchor G r s) (sk : s ≤ k) (u : Tree) :
    (C.ubook G r k).Legal (C.extended G r k) u ↔
      On G r T (C.extended G r k) u ∧ Valid G r u ∧ u x ≠ e := by
  have back : ∀ i ∈ C.extended G r k, ∀ g : {g : E // G.head g = i.val}, g ≠ T i →
      decide (g.val ≠ e.val) = true → C.ulevel G r k (G.tail g.val) ≠ 0 →
      C.ulevel G r k i.val ≤ C.ulevel G r k (G.tail g.val) := by
    intro i im g ne ok nz
    have lt := C.u_rise G r an sk im g ne (of_decide_eq_true ok)
    simp only [ulevel] at nz ⊢
    split at nz <;> split <;> omega
  rw [ubook,(C.u_layer G r an sk).restricted_iff _ back]
  constructor
  · rintro ⟨onsp,v,h⟩
    refine ⟨onsp,v,?_⟩
    intro eq
    have n : u x ≠ T x := fun a => C.split.neq G r ((C.vt G r).2.symm.trans (a.symm.trans eq))
    exact of_decide_eq_true (h x n) (congrArg Subtype.val eq)
  · rintro ⟨onsp,v,h⟩
    refine ⟨onsp,v,?_⟩
    intro i _
    apply decide_eq_true
    intro eq
    have ix : i = x := Subtype.ext ((u i).property.symm.trans
      ((congrArg G.head eq).trans e.property))
    subst i
    exact h (Subtype.ext eq)

theorem u_order (k : Nat) :
    ∃ L, (C.ubook G r k).Order (C.extended G r k) L := by
  apply SpineBook.chain_order _ (labels_listed G r C.split.fail.reduced C.split.fail.bound)
  apply List.Pairwise.imp_of_mem _ (C.coord_sorted G r k (d b.val - 1))
  intro i j mi mj lt
  obtain ⟨ki,ib⟩ := (C.mem_extended G r k i).mp mi
  obtain ⟨kj,jb⟩ := (C.mem_extended G r k j).mp mj
  simp only [ubook,Layer.restricted,ulevel,if_pos ib,if_pos jb]
  omega

theorem u_arm {s : Nat} (an : C.Anchor G r s) (u : Tree) :
    (C.ubook G r (d x.val)).Legal (C.extended G r (d x.val)) u ↔
      Fibre G r x f u ∧ C.Lower G r u := by
  rw [C.u_legal G r an an.le]
  constructor
  · rintro ⟨hs,v,_⟩
    have low : C.Lower G r u :=
      fun i ne => (C.mem_extended G r _ _).mp (hs i (Ne.symm ne))
    have eq : T x = u x := Classical.byContradiction fun h => Nat.lt_irrefl _ (low x h).1
    exact ⟨⟨v,eq.symm.trans (C.vt G r).2⟩,low⟩
  · rintro ⟨⟨v,eq⟩,low⟩
    exact ⟨fun i ne => (C.mem_extended G r _ _).mpr (low i (Ne.symm ne)),v,
      fun h => C.split.neq G r (eq.symm.trans h)⟩

end CutFrame
end Knuth
#print axioms Knuth.CutFrame.u_legal
#print axioms Knuth.CutFrame.u_order

