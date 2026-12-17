import EndpointRotation
set_option autoImplicit false
namespace Knuth
universe u v

/-- A predicate with a duplicate-free complete list. -/
def Listed {A : Type} (P : A → Prop) : Prop :=
  ∃ l : List A, l.Nodup ∧ ∀ a, a ∈ l ↔ P a

theorem listed_by_bound {A : Type} (P : A → Prop) (n : Nat)
    (bd : ∀ l : List A, l.Nodup → (∀ a ∈ l, P a) → l.length ≤ n) : Listed P := by
  classical
  have aux : ∀ k, ∀ l : List A, l.Nodup → (∀ a ∈ l, P a) → n ≤ l.length + k → Listed P := by
    intro k
    induction k with
    | zero =>
      intro l nd mem sz
      refine ⟨l,nd,fun a => ⟨mem a,?_⟩⟩
      intro pa
      apply Classical.byContradiction
      intro na
      have h := bd (a::l) (List.nodup_cons.mpr ⟨na,nd⟩) (by
        intro b hb
        exact (List.mem_cons.mp hb).elim (fun e => e.symm ▸ pa) (mem _))
      simp at h
      omega
    | succ k ih =>
      intro l nd mem sz
      by_cases extra : ∃ a, P a ∧ a ∉ l
      · obtain ⟨a,pa,na⟩ := extra
        exact ih (a::l) (List.nodup_cons.mpr ⟨na,nd⟩)
          (fun b hb => (List.mem_cons.mp hb).elim (fun e => e.symm ▸ pa) (mem _))
          (by rw [List.length_cons]; omega)
      exact ⟨l,nd,fun a => ⟨mem a,fun pa =>
        Classical.byContradiction (fun na => extra ⟨a,pa,na⟩)⟩⟩
  exact aux n [] (by simp) (by simp) (by simp)

theorem listed_of_cover {A : Type} {P : A → Prop} (l : List A)
    (cov : ∀ a, P a → a ∈ l) : Listed P :=
  listed_by_bound P l.length (fun _ nd mem => nd_cover_bound nd (fun a h => cov a (mem a h)))

theorem Listed.restrict {A : Type} {P Q : A → Prop}
    (h : Listed P) (sub : ∀ a, Q a → P a) : Listed Q := by
  obtain ⟨l,_,mem⟩ := h
  exact listed_of_cover l (fun a q => (mem a).mpr (sub a q))

theorem Listed.start {A : Type} {P : A → Prop}
    (h : Listed P) (a : A) (pa : P a) :
    ∃ l : List A, l.Nodup ∧ (∀ b, b ∈ l ↔ P b) ∧ l.head? = some a := by
  classical
  obtain ⟨l,nd,mem⟩ := h.restrict (Q := fun b => b ≠ a ∧ P b) (fun _ v => v.2)
  refine ⟨a::l,List.nodup_cons.mpr ⟨fun ha => ((mem a).mp ha).1 rfl,nd⟩,?_,rfl⟩
  intro b
  rw [List.mem_cons,mem]
  by_cases eq : b = a
  · subst b; simp [pa]
  · simp [eq]

namespace Strips

variable {A : Type} {B : Type}

/-- Disjoint cliques indexed by a Hamilton path, where each label,
    once allowed, stays allowed. Empty initial cliques are skipped. -/
theorem clique_strip (R : A → A → Prop) (allow : A → B → Prop)
    (finite : ∀ a, Listed (allow a)) (l : List A) (nd : l.Nodup) (adj : Adjacent R l)
    (mono : l.Pairwise (fun a b => ∀ c, allow a c → allow b c)) (req : B) :
    ∃ z : List (A × B), z.Nodup ∧ Adjacent (ProductMove R Ne) z ∧
      (∀ p, p ∈ z ↔ p.1 ∈ l ∧ allow p.1 p.2) ∧
      (∀ a, l.head? = some a → allow a req → z.head? = some (a,req)) ∧
      (∀ p, z.getLast? = some p → l.getLast? = some p.1) := by
  classical
  induction l generalizing req with
  | nil => exact ⟨[],by simp,trivial,by simp,by simp,by simp⟩
  | cons a l ih =>
    have nd' := List.nodup_cons.mp nd
    have mo := List.pairwise_cons.mp mono
    have ad : Adjacent R l := by cases l with | nil => trivial | cons => exact adj.2
    by_cases yes : ∃ c, allow a c
    · obtain ⟨c,ca,creq⟩ : ∃ c, allow a c ∧ (allow a req → c = req) := by
        by_cases ok : allow a req
        · exact ⟨req,ok,fun _ => rfl⟩
        obtain ⟨c,ca⟩ := yes
        exact ⟨c,ca,fun h => False.elim (ok h)⟩
      obtain ⟨k,kn,km,kh⟩ := (finite a).start c ca
      let d := k.getLast (by intro e; rw [e] at kh; cases kh)
      have kd : k.getLast? = some d := List.getLast?_eq_getLast _
      have da := (km d).mp (List.mem_of_getLast? kd)
      obtain ⟨tail,tn,ta,tm,th,tt⟩ := ih nd'.2 ad mo.2 d
      let block := k.map (fun b => (a,b))
      have bm : ∀ p, p ∈ block ↔ p.1 = a ∧ allow a p.2 := by
        rintro ⟨x,y⟩
        simp [block,km,eq_comm,and_comm]
      have bn : block.Nodup := nodup_map_mem _ _ kn
        (fun _ _ _ _ eq => congrArg Prod.snd eq)
      have ba : Adjacent (ProductMove R Ne) block :=
        adjacent_map (fun b => (a,b)) (fun _ _ h => Or.inr ⟨rfl,h⟩) _
          (adjacent_ne_of_nodup k kn)
      have bh : block.head? = some (a,c) := by simp [block,kh]
      have bt : block.getLast? = some (a,d) := by simp [block,kd]
      have tnz : ∀ x xs, l = x::xs → tail.head? = some (x,d) := by
        intro x xs eq
        subst l
        exact th x rfl (mo.1 x List.mem_cons_self d da)
      refine ⟨block ++ tail,List.pairwise_append.mpr ⟨bn,tn,?_⟩,
        adjacent_append _ _ ba ta ?_,?_,?_,?_⟩
      · intro p hp q hq eq
        subst q
        exact nd'.1 (((bm p).mp hp).1 ▸ ((tm p).mp hq).1)
      · intro p q hp hq
        obtain rfl := Option.some.inj (bt.symm.trans hp)
        cases l with
        | nil =>
          have no := ((tm q).mp (first_mem hq)).1
          contradiction
        | cons x xs =>
          obtain rfl := Option.some.inj ((tnz x xs rfl).symm.trans hq)
          exact Or.inl ⟨adj.1,rfl⟩
      · intro p
        rw [List.mem_append,bm,tm,List.mem_cons]
        by_cases eq : p.1 = a
        · rw [eq];simp
        · simp [eq]
      · intro x h reqok
        obtain rfl := Option.some.inj h
        simp [List.head?_append,bh,creq reqok]
      · intro p hp
        cases l with
        | nil =>
          have et : tail = [] := by
            cases tail with
            | nil => rfl
            | cons t ts => exact False.elim (List.not_mem_nil ((tm t).mp List.mem_cons_self).1)
          rw [et,List.append_nil] at hp
          obtain rfl := Option.some.inj (bt.symm.trans hp)
          rfl
        | cons x xs =>
          have aft := last_of_nonempty_append hp (tnz x xs rfl)
          exact tt p aft
    · obtain ⟨tail,tn,ta,tm,_,tt⟩ := ih nd'.2 ad mo.2 req
      refine ⟨tail,tn,ta,?_,?_,?_⟩
      · intro p
        rw [tm,List.mem_cons]
        constructor
        · exact fun h => ⟨Or.inr h.1,h.2⟩
        · rintro ⟨h,c⟩
          exact ⟨h.resolve_left (fun e => yes ⟨_,e ▸ c⟩),c⟩
      · intro x h c
        obtain rfl := Option.some.inj h
        exact False.elim (yes ⟨_,c⟩)
      · intro p hp
        cases l with
        | nil => exact False.elim (List.not_mem_nil ((tm p).mp (List.mem_of_getLast? hp)).1)
        | cons x xs => exact tt p hp

end Strips
end Knuth
#print axioms Knuth.Strips.clique_strip

