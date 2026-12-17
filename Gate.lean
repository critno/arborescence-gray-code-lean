import ArmOrders
set_option autoImplicit false
namespace Knuth.SpineBook
variable {V E : Type} {G : Digraph V E} {r : V} [DecidableEq V]
local notation "Tree" => ParentMap G r
local notation "Head" => {y : V // y ≠ r}
variable (K : SpineBook G r)


structure Starts {A : Type} (R : A → A → Prop) (P : A → Prop) (z : A) (L : List A) : Prop where
  hd : L.head? = some z
  nd : L.Nodup
  adj : Adjacent R L
  mem : ∀ a, a ∈ L ↔ P a

/-- x is the unique highest coordinate. The only free changed label is e
    there. Thus every nontrivial assignment in a raised book chooses e. -/
structure Gate (I : List Head) (x : Head) (e : {g : E // G.head g = x.val}) (s t : Nat) : Prop where
  finite : FiniteAt G r
  sorted : I.Pairwise (fun i j => K.rank i < K.rank j)
  range : ∀ i ∈ I, 0 < K.rank i ∧ K.rank i ≤ t
  mem : x ∈ I
  top : K.rank x = t
  bound : s ≤ t
  diff : e ≠ K.base x
  free : K.thresh x e = none
  unique : ∀ i ∈ I, ∀ g : {l : E // G.head l = i.val},
    g ≠ K.base i → K.thresh i g = none → i = x ∧ g.val = e.val

def pivot (x : Head) (e : {g : E // G.head g = x.val}) := replace G r K.base x e

def Core (I : List Head) (m : E → Bool) (t : Nat) (a : Tree) :=
  (K.raised m t).Legal I a ∧ a ≠ K.base

def Gain (I : List Head) (m : E → Bool) (t : Nat) (a : Tree) :=
  (K.raised m t).Legal I a ∧ ¬K.Legal I a

omit [DecidableEq V] in
theorem final_change {I : List Head} {a : Tree} (h : K.Legal I a) (ne : a ≠ K.base) :
    ∃ i ∈ I, a i ≠ K.base i ∧ K.thresh i (a i) = none := by
  obtain ⟨q,neq⟩ := cut_different_coordinate G r ne
  have hit : ∃ i ∈ I, a i ≠ K.base i := ⟨q,(h q (Ne.symm neq)).1,Ne.symm neq⟩
  obtain ⟨i,m,v,great⟩ := greatest_hit _ K.rank I hit
  refine ⟨i,m,v,?_⟩
  cases e : K.thresh i (a i) with
  | none => rfl
  | some u =>
    obtain ⟨j,ij,_,jn⟩ := (h i v).2 u e
    exact False.elim (Nat.not_le_of_gt ij (great j (h j jn).1 jn))

namespace Gate
variable {K : SpineBook G r} {I : List {y : V // y ≠ r}} {x : {y : V // y ≠ r}}
variable {e : {g : E // G.head g = x.val}} {s t : Nat}
variable (J : K.Gate I x e s t)
include J
local notation "pivot" => K.pivot x e


omit [DecidableEq V] in
theorem inj : ∀ i ∈ I, ∀ j ∈ I, K.rank i = K.rank j → i = j := sorted_inj J.sorted

omit [DecidableEq V] in
theorem terminal {m : E → Bool} {a : Tree} (good : K.Core I m t a) : a x = e := by
  obtain ⟨i,im,ne,eq⟩ := (K.raised m t).final_change good.1 good.2
  have fr : K.thresh i (a i) = none := by
    simp only [raised] at eq
    split at eq
    · contradiction
    exact eq
  obtain ⟨ix,ev⟩ := J.unique i im _ ne fr
  subst i;exact Subtype.ext ev

theorem jump : Exchange G r K.base pivot :=
  exchange_replace G r _ _ _ fun eq => J.diff (Subtype.ext eq.symm)

theorem changed : pivot ≠ K.base := by
  intro eq
  exact J.diff ((replace_at G r K.base x e).symm.trans (congrArg (fun a : Tree => a x) eq))

theorem ordinary : K.Legal I pivot := by
  intro i ne
  by_cases ix : i = x
  · subst i
    refine ⟨J.mem,?_⟩
    intro k eq
    rw [SpineBook.pivot,replace_at,J.free] at eq
    contradiction
  exact False.elim (ne (replace_away G r _ _ _ _ ix))

theorem present {m : E → Bool} (ok : K.Eligible I s m) : K.Core I m t pivot :=
  ⟨K.baseline ok J.bound J.ordinary,J.changed⟩

theorem core_order {m : E → Bool} (ok : K.Eligible I s m) :
    ∃ L, Starts (Exchange G r) (K.Core I m t) pivot L := by
  obtain ⟨L,o⟩ := (K.raised m t).chain_order J.finite I J.sorted
  obtain ⟨U,rfl⟩ := List.head?_eq_some_iff.mp (show L.head? = some K.base from o.hd)
  have mem : ∀ a, a ∈ U ↔ K.Core I m t a := by
    intro a
    constructor
    · intro ma
      exact ⟨(o.mem _).mp (List.mem_cons_of_mem _ ma),
        fun eq => (List.nodup_cons.mp o.nd).1 (eq ▸ ma)⟩
    · intro h
      exact (List.mem_cons.mp ((o.mem _).mpr h.1)).resolve_left h.2
  have live := (mem _).mpr (J.present ok)
  cases U with
  | nil => contradiction
  | cons a tl =>
    have ax := J.terminal ((mem a).mp List.mem_cons_self)
    obtain ⟨i,_,same⟩ := o.adj.1
    have ix : i = x := by
      apply Classical.byContradiction
      intro ne
      exact J.diff (ax.symm.trans (Subtype.ext (same x (Ne.symm ne)).symm))
    subst i
    have eq : a = pivot := by
      funext j
      by_cases jx : j = x
      · subst j;exact ax.trans (replace_at G r _ _ _).symm
      exact (Subtype.ext (same j jx).symm).trans (replace_away G r _ _ _ _ jx).symm
    exact ⟨a::tl,⟨congrArg some eq,(List.nodup_cons.mp o.nd).2,o.adj.2,mem⟩⟩

end Gate
end Knuth.SpineBook
#print axioms Knuth.SpineBook.Gate.core_order

