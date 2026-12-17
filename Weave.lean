import SplitSlice
set_option autoImplicit false
namespace Knuth.SpineBook
variable {V E : Type} {G : Digraph V E} {r : V} [DecidableEq V]
local notation "Tree" => ParentMap G r
local notation "Head" => {y : V // y ≠ r}
variable (K : SpineBook G r)


omit [DecidableEq V] in
theorem Starts.merge {A : Type} {R : A → A → Prop} {P Q : A → Prop} {a z : A} {L M : List A}
    (h : Starts R P a L) (last : L.getLast? = some z) (g : Starts R Q z M)
    (single : ∀ x, P x → Q x → x = z) : ∃ F, Starts R (fun x => P x ∨ Q x) a F := by
  obtain ⟨F,rfl⟩ := List.getLast?_eq_some_iff.mp last
  obtain ⟨nf,_,cross⟩ := List.pairwise_append.mp h.nd
  have zm : z ∈ M := List.mem_of_mem_head? (by rw [g.hd];exact rfl)
  refine ⟨F ++ M,?_,List.pairwise_append.mpr ⟨nf,g.nd,?_⟩,attach_chain h.adj g.hd g.adj,?_⟩
  · rw [List.head?_append,g.hd]
    simpa only [List.head?_append,List.head?_cons] using h.hd
  · intro i mi j mj eq
    subst j
    exact cross i mi z List.mem_cons_self
      (single i ((h.mem i).mp (List.mem_append_left _ mi)) ((g.mem i).mp mj))
  · intro i
    rw [← h.mem,← g.mem,List.mem_append,List.mem_append,List.mem_singleton]
    constructor
    · exact fun w => w.imp_left Or.inl
    · rintro ((m|eq)|m)
      · exact Or.inl m
      · subst i;exact Or.inr zm
      · exact Or.inr m

namespace Gate
variable {K : SpineBook G r} {I : List {y : V // y ≠ r}} {x : {y : V // y ≠ r}}
variable {e : {g : E // G.head g = x.val}} {s t : Nat}
variable (J : K.Gate I x e s t)
include J
local notation "pivot" => K.pivot x e

variable {A : Type} (R : A → A → Prop) (M : A → E → Bool)
local notation "Edge" => ProductMove R (Exchange G r)

/-- At a new row carry the current columns backwards and continue at the
    pivot with their complementary slice. No rectangularity assumption:
    later rows may introduce arbitrarily many new eligible labels. -/
theorem weave (u : A) (tail : List A)
    (nd : (u::tail).Nodup) (ad : Adjacent R (u::tail))
    (ok : ∀ v ∈ u::tail, K.Eligible I s (M v))
    (up : (u::tail).Pairwise (fun v w => ∀ z, M v z = true → M w z = true))
    (m : E → Bool) (mh : ∀ z, m z = true → M u z = true) (b : Bool) :
    ∃ L, Starts Edge (fun p =>
      p.1 = u ∧ K.Slice I x e m t b p.2 ∨ p.1 ∈ tail ∧ K.Core I (M p.1) t p.2)
      (u,pivot) L := by
  induction tail generalizing u m b with
  | nil =>
    obtain ⟨D,o⟩ := J.slice_order (eligible_of_sub (ok _ List.mem_cons_self) mh) b
    refine ⟨snake [u] D,?_,nodup_snake _ _ nd o.nd,
      adjacent_snake (fun _ _ => exchange_symm G r) _ _ ad o.adj,?_⟩
    · simp [snake,o.hd]
    · intro p
      simp only [mem_snake,List.mem_singleton,o.mem,List.not_mem_nil,false_and,or_false]
  | cons v tail ih =>
    have uv := (List.pairwise_cons.mp up).1 v List.mem_cons_self
    have full := ok v (List.mem_cons_of_mem _ List.mem_cons_self)
    have mh' := fun z tag => uv z (mh z tag)
    have uv' := List.nodup_cons.mp nd
    have notV : u ≠ v := fun eq => uv'.1 (eq.symm ▸ List.mem_cons_self)
    have notU : u ∉ tail := fun m0 => uv'.1 (List.mem_cons_of_mem _ m0)
    have notT : v ∉ tail := (List.nodup_cons.mp uv'.2).1
    obtain ⟨D,o⟩ := J.slice_order (eligible_of_sub full mh') b
    obtain ⟨L,rest⟩ := ih v uv'.2 ad.2 (fun a ma => ok a (List.mem_cons_of_mem _ ma))
      (List.pairwise_cons.mp up).2 (minus (M v) m) (minus_sub _ _) (!b)
    have first : Starts Edge (fun p => (p.1 = u ∨ p.1 = v) ∧ K.Slice I x e m t b p.2)
        (u,pivot) (snake [u,v] D) := by
      refine ⟨?_,nodup_snake _ _ (by simp [notV]) o.nd,
        adjacent_snake (fun _ _ => exchange_symm G r) _ _ ⟨ad.1,trivial⟩ o.adj,?_⟩
      · obtain ⟨t0,eq⟩ := List.head?_eq_some_iff.mp o.hd
        rw [eq];rfl
      · intro p
        simp [mem_snake,o.mem]
    have last : (snake [u,v] D).getLast? = some (v,pivot) := by
      simp [snake,List.getLast?_append,o.hd]
    have one : ∀ p, ((p.1 = u ∨ p.1 = v) ∧ K.Slice I x e m t b p.2) →
        (p.1 = v ∧ K.Slice I x e (minus (M v) m) t (!b) p.2 ∨
          p.1 ∈ tail ∧ K.Core I (M p.1) t p.2) → p = (v,pivot) := by
      rintro ⟨w,a⟩ ⟨uw,slice⟩ (⟨wv,slice'⟩|⟨wt,_⟩)
      · exact Prod.ext wv ((J.split_slice full mh' b a).2 slice slice')
      · rcases uw with wu|wv
        · exact False.elim (notU (wu ▸ wt))
        · exact False.elim (notT (wv ▸ wt))
    obtain ⟨F,h⟩ := first.merge last rest one
    refine ⟨F,h.hd,h.nd,h.adj,?_⟩
    rintro ⟨w,a⟩
    rw [h.mem]
    simp only [List.mem_cons]
    constructor
    · rintro (⟨wu|wv,sl⟩|⟨wv,sl⟩|⟨wt,co⟩)
      · exact Or.inl ⟨wu,sl⟩
      · subst w;exact Or.inr ⟨Or.inl rfl,(J.split_slice full mh' b a).1.mpr (Or.inl sl)⟩
      · subst w;exact Or.inr ⟨Or.inl rfl,(J.split_slice full mh' b a).1.mpr (Or.inr sl)⟩
      · exact Or.inr ⟨Or.inr wt,co⟩
    · rintro (⟨wu,sl⟩|⟨wv|wt,co⟩)
      · exact Or.inl ⟨Or.inl wu,sl⟩
      · subst w
        rcases (J.split_slice full mh' b a).1.mp co with sl|sl
        · exact Or.inl ⟨Or.inr rfl,sl⟩
        · exact Or.inr (Or.inl ⟨rfl,sl⟩)
      · exact Or.inr (Or.inr ⟨wt,co⟩)

end Gate
end Knuth.SpineBook
#print axioms Knuth.SpineBook.Gate.weave

