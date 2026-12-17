import Knuth
set_option autoImplicit false
namespace Knuth

inductive Deck where
  | low | mid | high
  deriving DecidableEq

namespace Deck
def Edge (a b : Deck) : Prop := a ≠ b ∧ (a = mid ∨ b = mid)
def other : Deck → Deck
  | low => high
  | mid => mid
  | high => low

variable {A : Type} {R : A → A → Prop}
local notation "Step" => ProductMove Edge R

theorem dbl_adj (sym : ∀ a b, R a b → R b a)
    (i j : Deck) (ij : Edge i j) (l : List A) (ad : Adjacent R l) :
    Adjacent Step (snake [i,j] l) :=
  adjacent_snake sym _ _ ⟨ij,trivial⟩ ad

theorem dbl_end (i j : Deck) (l : List A) (a : A) (hd : l.head? = some a) :
    (snake [i,j] l).getLast? = some (j,a) := by
  simp [snake, List.getLast?_append,hd]

theorem dbl_start (i j : Deck) (l : List A) (a : A) (hd : l.head? = some a) :
    (snake [i,j] l).head? = some (i,a) := by
  obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp hd
  rfl

/-- Add the common part of three equal paths from the inside out. -/
theorem add_common (pref : List A) (c : A)
    (ad : Adjacent R (pref ++ [c])) (nd : (pref ++ [c]).Nodup)
    (body : List (Deck × A)) (bn : body.Nodup) (ba : Adjacent Step body)
    (bh : body.head? = some (low,c))
    (dis : ∀ p ∈ body, p.2 ∉ pref) :
    ∃ out : List (Deck × A), out.Nodup ∧ Adjacent Step out ∧
      (∀ p, p ∈ out ↔ p.2 ∈ pref ∨ p ∈ body) ∧
      ∃ d, d ≠ mid ∧ out.head? = (pref ++ [c]).head?.map (d,·) := by
  induction pref with
  | nil => exact ⟨body,bn,ba,by simp,low,by decide,bh⟩
  | cons a l ih =>
    have n := List.nodup_cons.mp nd
    obtain ⟨t,tn,ta,tm,d,dm,th⟩ := ih (adjacent_append_parts [a] _ ad).2.1 n.2
      (fun p h m => dis p h (List.mem_cons_of_mem _ m))
    obtain ⟨x,hx⟩ : ∃ x, (l ++ [c]).head? = some x := by
      cases l with
      | nil => exact ⟨c,rfl⟩
      | cons b _ => exact ⟨b,rfl⟩
    have ax := (adjacent_append_parts [a] (l ++ [c]) ad).2.2 a x rfl hx
    rw [hx] at th
    have miss : ∀ i, (i,a) ∉ t := by
      intro i m
      rcases (tm _).1 m with h|h
      · exact n.1 (List.mem_append_left _ h)
      exact dis _ h List.mem_cons_self
    refine ⟨(other d,a)::(mid,a)::(d,a)::t,?_,?_,?_,other d,?_,rfl⟩
    · cases d <;> first | contradiction | simp [other,miss,tn]
    · obtain ⟨q,rfl⟩ := List.head?_eq_some_iff.mp th
      refine ⟨Or.inl ⟨?_,rfl⟩,Or.inl ⟨?_,rfl⟩,Or.inr ⟨rfl,ax⟩,ta⟩
      · cases d <;> first | contradiction | simp [Edge,other]
      exact ⟨Ne.symm dm,Or.inl rfl⟩
    · rintro ⟨i,y⟩
      cases d <;> cases i <;> simp [tm,other,or_assoc] <;> contradiction
    · cases d <;> first | contradiction | simp [other]

/-- Glue two doubled runs to a final high run. The extra run may be empty. -/
theorem three_layers (sym : ∀ a b, R a b → R b a)
    (pref core extra top : List A) (c base : A)
    (ch : core.head? = some c) (th : top.head? = some c)
    (bh : (pref ++ [c]).head? = some base)
    (cn : (pref ++ core).Nodup) (ca : Adjacent R (pref ++ core))
    (tn : (pref ++ top).Nodup) (ta : Adjacent R (pref ++ top))
    (en : (pref ++ [c] ++ extra).Nodup) (ea : Adjacent R (pref ++ [c] ++ extra))
    (ec : ∀ x ∈ extra, x ∉ core) (et : ∀ x ∈ extra, x ∉ top) :
    ∃ out : List (Deck × A), out.Nodup ∧ Adjacent Step out ∧
      (∀ i a, (i,a) ∈ out ↔ match i with
        | low => a ∈ pref ++ core
        | mid => a ∈ pref ++ core ∨ a ∈ extra
        | high => a ∈ pref ++ top ∨ a ∈ extra) ∧
      ∃ d, out.head? = some (d,base) := by
  let front := snake [low,mid] core
  let bridge := snake [mid,high] extra
  let back := snake [high] top
  let body := front ++ (bridge ++ back)
  have pc := List.pairwise_append.mp cn
  have pt := List.pairwise_append.mp tn
  have pe := List.pairwise_append.mp en
  have ax := adjacent_append_parts _ _ ea
  have hc : front.head? = some (low,c) := dbl_start _ _ _ _ ch
  have lc : front.getLast? = some (mid,c) := dbl_end _ _ _ _ ch
  have ht : back.head? = some (high,c) := by simp [back, snake,th]
  have lne : low ≠ mid := by decide
  have hne : high ≠ mid := by decide
  have bn : body.Nodup := by
    refine List.pairwise_append.mpr ⟨nodup_snake _ _ (by simp) pc.2.1,
      List.pairwise_append.mpr ⟨nodup_snake _ _ (by simp) pe.2.1,
        nodup_snake _ _ (by simp) pt.2.1,?_⟩,?_⟩
    · intro x hx y hy eq
      subst y
      exact et _ ((mem_snake _ _ _).1 hx).2 ((mem_snake _ _ _).1 hy).2
    · intro x hx y hy eq
      subst y
      obtain ⟨m,u⟩ := (mem_snake _ _ _).1 hx
      rcases List.mem_append.mp hy with h|h
      · exact ec _ ((mem_snake _ _ _).1 h).2 u
      have e : x.1 = high := List.mem_singleton.mp ((mem_snake _ _ _).1 h).1
      simp [e] at m
  have ba : Adjacent Step body := by
    have af : Adjacent Step front := dbl_adj sym _ _ ⟨lne,Or.inr rfl⟩ _ (adjacent_append_parts _ _ ca).2.1
    have ab : Adjacent Step bridge := dbl_adj sym _ _ ⟨Ne.symm hne,Or.inl rfl⟩ _ ax.2.1
    have atp : Adjacent Step back := adjacent_snake sym _ _ trivial (adjacent_append_parts _ _ ta).2.1
    by_cases he : extra = []
    · have bz : bridge = [] := by simp [bridge,he,snake]
      unfold body
      rw [bz,List.nil_append]
      refine adjacent_append _ _ af atp ?_
      intro x y hx hy
      rw [lc] at hx
      rw [ht] at hy
      cases hx;cases hy
      exact Or.inl ⟨⟨Ne.symm hne,Or.inl rfl⟩,rfl⟩
    obtain ⟨z,hz⟩ : ∃ z, extra.head? = some z := by
      cases extra with
      | nil => contradiction
      | cons x _ => exact ⟨x,rfl⟩
    have cz := ax.2.2 c z List.getLast?_concat hz
    have hb : bridge.head? = some (mid,z) := dbl_start _ _ _ _ hz
    have lb : bridge.getLast? = some (high,z) := dbl_end _ _ _ _ hz
    refine adjacent_append _ _ af (adjacent_append _ _ ab atp ?_) ?_
    · intro x y hx hy
      rw [lb] at hx
      rw [ht] at hy
      cases hx;cases hy
      exact Or.inr ⟨rfl,sym _ _ cz⟩
    · intro x y hx hy
      rw [lc] at hx
      rw [List.head?_append,hb] at hy
      cases hx;cases hy
      exact Or.inr ⟨rfl,cz⟩
  have dis : ∀ p ∈ body, p.2 ∉ pref := by
    intro p hp m
    rcases List.mem_append.mp hp with h|h
    · exact pc.2.2 _ m _ ((mem_snake _ _ _).1 h).2 rfl
    rcases List.mem_append.mp h with h|h
    · exact pe.2.2 _ (List.mem_append_left _ m) _ ((mem_snake _ _ _).1 h).2 rfl
    exact pt.2.2 _ m _ ((mem_snake _ _ _).1 h).2 rfl
  have bodyh : body.head? = some (low,c) := by unfold body;rw [List.head?_append,hc];rfl
  obtain ⟨out,on',oa,om,d,_,oh⟩ := add_common pref c ax.1 pe.1 body bn ba bodyh dis
  refine ⟨out,on',oa,?_,d,by rw [oh,bh];rfl⟩
  intro i a
  cases i <;> simp [om,body,front,bridge,back,mem_snake,or_assoc,or_left_comm,or_comm]

end Deck
end Knuth

#print axioms Knuth.Deck.three_layers

