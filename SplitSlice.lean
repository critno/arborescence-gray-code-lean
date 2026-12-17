import GainOrder
set_option autoImplicit false
namespace Knuth.SpineBook
variable {V E : Type} {G : Digraph V E} {r : V} [DecidableEq V]
local notation "Tree" => ParentMap G r
local notation "Head" => {y : V // y ≠ r}
variable (K : SpineBook G r)


def minus (full part : E → Bool) : E → Bool := fun z => full z && !part z

/-- A group of columns sharing the same extra labels, with (true) or
    without (false) the ordinary columns. The pivot is always included. -/
def Slice (I : List Head) (x : Head) (e : {g : E // G.head g = x.val})
    (m : E → Bool) (t : Nat) (b : Bool) (a : Tree) :=
  a = K.pivot x e ∨ K.Core I m t a ∧ (b = true ∨ ¬ K.Legal I a)

namespace Gate
variable {K : SpineBook G r} {I : List {y : V // y ≠ r}} {x : {y : V // y ≠ r}}
variable {e : {g : E // G.head g = x.val}} {s t : Nat}
variable (J : K.Gate I x e s t)
include J
local notation "pivot" => K.pivot x e

variable {m h : E → Bool}

omit J [DecidableEq V] in
theorem eligible_of_sub (good : K.Eligible I s h) (mh : ∀ z, m z = true → h z = true) :
    K.Eligible I s m := fun i im a hit => good i im a (mh _ hit)

omit J [DecidableEq V] in
theorem minus_sub (h m : E → Bool) : ∀ z, minus h m z = true → h z = true :=
  fun _ tag => (Bool.and_eq_true_iff.mp tag).1

theorem full_slice (good : K.Eligible I s m) (a : Tree) :
    K.Slice I x e m t true a ↔ K.Core I m t a := by
  constructor
  · rintro (eq|⟨v,_⟩)
    · exact eq.symm ▸ J.present good
    exact v
  · intro v;exact Or.inr ⟨v,Or.inl rfl⟩

omit J in
theorem lean_slice (a : Tree) :
    K.Slice I x e m t false a ↔ a = pivot ∨ K.Gain I m t a := by
  constructor
  · rintro (eq|⟨⟨v,_⟩,b|no⟩)
    · exact Or.inl eq
    · contradiction
    · exact Or.inr ⟨v,no⟩
  · rintro (eq|⟨v,no⟩)
    · exact Or.inl eq
    exact Or.inr ⟨⟨v,fun eq => no (eq ▸ K.legal_base I)⟩,Or.inr no⟩

theorem slice_order (good : K.Eligible I s m) (b : Bool) :
    ∃ L, Starts (Exchange G r) (K.Slice I x e m t b) pivot L := by
  cases b with
  | true =>
    obtain ⟨L,o⟩ := J.core_order good
    exact ⟨L,o.hd,o.nd,o.adj,fun a => (o.mem a).trans (J.full_slice good a).symm⟩
  | false =>
    obtain ⟨L,o⟩ := J.gain_order good
    exact ⟨L,o.hd,o.nd,o.adj,fun a => (o.mem a).trans (lean_slice a).symm⟩

theorem split_slice (good : K.Eligible I s h) (mh : ∀ z, m z = true → h z = true)
    (b : Bool) (a : Tree) :
    (K.Core I h t a ↔ K.Slice I x e m t b a ∨ K.Slice I x e (minus h m) t (!b) a) ∧
    (K.Slice I x e m t b a → K.Slice I x e (minus h m) t (!b) a → a = pivot) := by
  have am := eligible_of_sub good mh
  have dm := eligible_of_sub good (minus_sub h m)
  have dis : ∀ z, m z = true → minus h m z ≠ true := by
    intro z tag; simp [minus,tag]
  have all : (fun z => m z || minus h m z) = h := by
    funext z
    cases e0 : m z with
    | false => simp [minus,e0]
    | true => simp [mh z e0]
  have parts := K.union_law am dm J.bound J.inj a
  rw [all] at parts
  have common := K.intersection_law am dm J.bound dis a
  constructor
  · constructor
    · rintro ⟨v,ne⟩
      by_cases old : K.Legal I a
      · obtain ⟨m1,m2⟩ := common.mpr old
        cases b with
        | true => exact Or.inl (Or.inr ⟨⟨m1,ne⟩,Or.inl rfl⟩)
        | false => exact Or.inr (Or.inr ⟨⟨m2,ne⟩,Or.inl rfl⟩)
      exact (parts.mp v).imp
        (fun m1 => Or.inr ⟨⟨m1,ne⟩,Or.inr old⟩)
        (fun m2 => Or.inr ⟨⟨m2,ne⟩,Or.inr old⟩)
    · rintro ((eq|⟨⟨v,ne⟩,_⟩)|(eq|⟨⟨v,ne⟩,_⟩))
      · exact eq.symm ▸ J.present good
      · exact ⟨parts.mpr (Or.inl v),ne⟩
      · exact eq.symm ▸ J.present good
      · exact ⟨parts.mpr (Or.inr v),ne⟩
  · rintro (eq|⟨v,p⟩) (eq'|⟨w,q⟩)
    · exact eq
    · exact eq
    · exact eq'
    have old := common.mp ⟨v.1,w.1⟩
    have bt := p.resolve_right (fun n => n old)
    have bf := q.resolve_right (fun n => n old)
    rw [bt] at bf; contradiction

end Gate
end Knuth.SpineBook
#print axioms Knuth.SpineBook.Gate.split_slice

