import Weave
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

variable {A : Type} (R : A → A → Prop) (M : A → E → Bool)
local notation "Edge" => ProductMove R (Exchange G r)

theorem weave_all {L : List A} {z : A} (start : L.head? = some z)
    (nd : L.Nodup) (ad : Adjacent R L)
    (ok : ∀ v ∈ L, K.Eligible I s (M v))
    (up : L.Pairwise (fun v w => ∀ y, M v y = true → M w y = true)) :
    ∃ F, Starts Edge (fun p => p.1 ∈ L ∧ K.Core I (M p.1) t p.2)
      (z,pivot) F := by
  obtain ⟨U,rfl⟩ := List.head?_eq_some_iff.mp start
  obtain ⟨F,h⟩ := J.weave R M z U nd ad ok up (M z) (fun _ a => a) true
  refine ⟨F,h.hd,h.nd,h.adj,?_⟩
  rintro ⟨i,a⟩
  rw [h.mem]
  simp only [List.mem_cons,J.full_slice (ok z List.mem_cons_self)]
  constructor
  · rintro (⟨eq,o⟩|⟨mi,o⟩)
    · subst i;exact ⟨Or.inl rfl,o⟩
    exact ⟨Or.inr mi,o⟩
  · rintro ⟨eq|mi,o⟩
    · subst i;exact Or.inl ⟨rfl,o⟩
    exact Or.inr ⟨mi,o⟩

/-- Put the first listing on the default column; from its last row jump
    to the pivot, then run the monotone group listing. -/
theorem all_rows {P L : List A} {Y z : A} (hp : P.head? = some Y) (pz : P.getLast? = some z)
    (pn : P.Nodup) (pa : Adjacent R P) (start : L.head? = some z)
    (nd : L.Nodup) (ad : Adjacent R L) (same : ∀ v, v ∈ P ↔ v ∈ L)
    (ok : ∀ v ∈ L, K.Eligible I s (M v))
    (up : L.Pairwise (fun v w => ∀ y, M v y = true → M w y = true)) :
    ∃ F, Starts Edge (fun p => p.1 ∈ L ∧ (K.raised (M p.1) t).Legal I p.2)
      (Y,K.base) F := by
  obtain ⟨F,h⟩ := J.weave_all R M start nd ad ok up
  let col := fun v : A => (v,K.base)
  let D := P.map col
  have hd : D.head? = some (Y,K.base) := by simp [D,col,hp]
  have dz : D.getLast? = some (z,K.base) := by simp [D,col,pz]
  have dp : D.Nodup := by
    apply List.pairwise_map.mpr
    exact pn.imp fun ne e0 => ne (congrArg Prod.fst e0)
  have da : Adjacent Edge D := adjacent_map col (fun _ _ mv => Or.inl ⟨mv,rfl⟩) P pa
  have dm : ∀ p : A × Tree, p ∈ D ↔ p.1 ∈ L ∧ p.2 = K.base := by
    rintro ⟨i,a⟩
    constructor
    · intro m
      obtain ⟨v,mv,eq⟩ := List.mem_map.mp m
      cases eq;exact ⟨(same _).mp mv,rfl⟩
    · rintro ⟨mi,eq⟩
      change a = K.base at eq
      subst a
      exact List.mem_map.mpr ⟨_,(same _).mpr mi,rfl⟩
  refine ⟨D ++ F,by rw [List.head?_append,hd];rfl,
    List.pairwise_append.mpr ⟨dp,h.nd,?_⟩,adjacent_append _ _ da h.adj ?_,?_⟩
  · intro i mi j mj eq
    subst j
    exact ((h.mem i).mp mj).2.2 ((dm i).mp mi).2
  · intro i j zi zj
    have iz := Option.some.inj (zi.symm.trans dz)
    have jz := Option.some.inj (zj.symm.trans h.hd)
    subst i;subst j
    exact Or.inr ⟨rfl,J.jump⟩
  · intro p
    rw [List.mem_append,dm,h.mem]
    constructor
    · rintro (⟨m,eq⟩|⟨m,v,_⟩)
      · exact ⟨m,by rw [eq];exact (K.raised (M p.1) t).legal_base I⟩
      · exact ⟨m,v⟩
    · rintro ⟨m,v⟩
      by_cases eq : p.2 = K.base
      · exact Or.inl ⟨m,eq⟩
      · exact Or.inr ⟨m,v,eq⟩

end Gate
end Knuth.SpineBook
#print axioms Knuth.SpineBook.Gate.all_rows

