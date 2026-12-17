import TwinSweep
set_option autoImplicit false
namespace Knuth.Twins
open Frontier
universe u
variable {A : Type u} {R : A → A → Prop} {S p q U : List A}

theorem seg_symm (isRow : A → Bool) (sym : ∀ a b, R a b → R b a) :
    ∀ a b, SegmentMove isRow R a b → SegmentMove isRow R b a := by
  intro a b e
  rcases e with h | h
  · exact Or.inl ⟨h.1.symm,h.1 ▸ h.2.1,Ne.symm h.2.2⟩
  · exact Or.inr ⟨sym _ _ h.1,fun h₁ h₂ => (h.2 h₂ h₁).symm⟩

theorem seg_rows (isRow : A → Bool)
    (d : List (Bool × A)) (adj : Adjacent (ProductMove Ne R) d)
    (rows : ∀ a ∈ d, isRow a.2 = true) : Adjacent (SegmentMove isRow R) d := by
  rw [← List.map_id d]
  refine adjacent_map_mem id _ adj ?_
  intro i hi j hj e
  change SegmentMove isRow R i j
  rcases e with h | h
  · exact Or.inl ⟨h.2,rows _ hi,h.1⟩
  · exact Or.inr ⟨h.2,fun _ _ => h.1⟩

theorem covered_by_anchors [DecidableEq A]
    (m : Plan R S (p ++ q)) (f g : A → Bool) (ap : Apart p q)
    (a : Bool × A) :
    ((m.owner a.2 ∈ p ∧ (a.2 ∉ S → a.1 = f a.2)) ∨
      (m.owner a.2 ∈ q ∧ (a.2 ∉ S → a.1 = g a.2))) ↔
      a.2 ∈ S ∨ (a.2 ∈ p ++ q ∧ a.1 = chooseTrack p f g a.2) := by
  by_cases sa : a.2 ∈ S
  · have ma := (m.use a.2 sa).1
    rw [List.mem_append] at ma
    simp [sa,ma]
  · rw [m.skip _ sa,List.mem_append]
    by_cases pa : a.2 ∈ p
    · have nq := ap _ pa
      simp [sa,pa,nq,chooseTrack]
    · simp [sa,pa,chooseTrack]

theorem join_three {B : Type u} {E : B → B → Prop} {l d r : List B}
    {x y z w : B} (sym : ∀ a b, E a b → E b a)
    (lh : Trip E x y l) (rh : Trip E z w r) (da : Adjacent E d)
    (ln : l.Nodup) (dn : d.Nodup) (rn : r.Nodup)
    (off : Apart l r) (apart : ∀ i ∈ d, i ∉ l ∧ i ∉ r)
    (hne : d ≠ []) (link : ∀ a, d.head? = some a → E y a)
    (back : ∀ a, d.getLast? = some a → E a w) :
    Trip E x z (l ++ d ++ r.reverse) ∧ (l ++ d ++ r.reverse).Nodup := by
  have ld : Adjacent E (l ++ d) := by
    apply adjacent_append _ _ lh.adj da
    intro a b la hb
    have e : y = a := Option.some.inj (lh.finish.symm.trans la)
    subst a
    exact link b hb
  refine ⟨⟨by simp [List.head?_append,lh.start],
    by simp [List.getLast?_append,rh.start],?_⟩,?_⟩
  · apply adjacent_append _ _ ld (adjacent_reverse sym _ rh.adj)
    intro a b la hb
    have e : w = b := Option.some.inj ((show r.reverse.head? = some w by
      rw [List.head?_reverse,rh.finish]).symm.trans hb)
    subst b
    apply back
    rw [List.getLast?_append] at la
    cases h : d.getLast? with
    | none => exact (hne (List.getLast?_eq_none_iff.mp h)).elim
    | some u => simpa [h] using la
  · rw [List.Nodup,List.pairwise_append,List.pairwise_append]
    refine ⟨⟨ln,dn,?_⟩,List.pairwise_reverse.mpr (rn.imp fun e => Ne.symm e),?_⟩
    · intro a ha b hb e;subst b
      exact (apart a hb).1 ha
    · intro a ha b hb e;subst b
      have ar := List.mem_reverse.mp hb
      rcases List.mem_append.mp ha with ml | md
      · exact off a ml ar
      · exact (apart a md).2 ar

/-- Physical two-path splice. Both endpoints' tracks are fixed *independently*;
    a singleton endpoint path is allowed. No covering or track assignment is
    imposed on the two input paths. -/
theorem splice_two_physical [DecidableEq A]
    (R : A → A → Prop) (sym : ∀ x y, R x y → R y x) (isRow : A → Bool)
    (S : List A) (runs : List (Bool × List A)) (p q : List A)
    (Y M first Z X W : A) (b c : Bool)
    (sh : S.head? = some Y) (sm : S.getLast? = some M)
    (sr : ∀ y ∈ S, isRow y = true)
    (good : ∀ k ∈ runs, k.2 ≠ [] ∧ ∀ y ∈ k.2, isRow y = k.1)
    (alt : Adjacent Ne (runs.map Prod.fst))
    (th : (runs.flatMap Prod.snd).head? = some first) (sf : isRow first = false)
    (tz : (runs.flatMap Prod.snd).getLast? = some Z)
    (adj : Adjacent R (S ++ runs.flatMap Prod.snd))
    (nd : (S ++ runs.flatMap Prod.snd).Nodup)
    (pp : Trip R X M p) (qq : Trip R W Z q)
    (pn : p.Nodup) (qn : q.Nodup) (apart : Apart p q) (hit : Y ∈ p ++ q)
    (on : ∀ y ∈ p ++ q, y ∈ S ++ runs.flatMap Prod.snd ∧ isRow y = true)
    (por : Portions p q runs) :
    ∃ L : List (Bool × A), Trip (SegmentMove isRow R) (b,X) (c,W) L ∧ L.Nodup ∧
      ∀ a, a ∈ L ↔ a.2 ∈ S ++ runs.flatMap Prod.snd ∧ (a.1 = true → isRow a.2 = true) := by
  have ha := adjacent_append_parts _ _ adj
  have hn := List.pairwise_append.mp nd
  have ext : Apart (runs.flatMap Prod.snd) S := fun x h hs => hn.2.2 x hs x h rfl
  have ur : ∀ y ∈ p ++ q, isRow y = true := fun y h => (on y h).2
  obtain ⟨plan⟩ := plan_exists sh hit ha.1 hn.1
  obtain ⟨f,l,fp,lp,ln,lm⟩ := spread_trip plan sym p
    (fun _ h => List.mem_append_left q h) pp pn b
  obtain ⟨g,r,gq,rq,rn,rm⟩ := spread_trip plan sym q
    (fun _ h => List.mem_append_right p h) qq qn c
  let tr := chooseTrack p f g
  have lr : ∀ a, a ∈ l ∨ a ∈ r ↔ a.2 ∈ S ∨ (a.2 ∈ p ++ q ∧ a.1 = tr a.2) := by
    intro a
    rw [lm,rm]
    exact covered_by_anchors plan f g apart a
  have rowLR : ∀ a, a ∈ l ∨ a ∈ r → isRow a.2 = true := by
    intro a h
    exact ((lr a).mp h).elim (sr a.2) (fun e => ur _ e.1)
  have lps : Trip (SegmentMove isRow R) (b,X) (outgoing S M (f M),M) l :=
    ⟨lp.start,lp.finish,seg_rows isRow _ lp.adj (fun a h => rowLR a (Or.inl h))⟩
  have rqs : Trip (SegmentMove isRow R) (c,W) (outgoing S Z (g Z),Z) r :=
    ⟨rq.start,rq.finish,seg_rows isRow _ rq.adj (fun a h => rowLR a (Or.inr h))⟩
  obtain ⟨d,da,dn,dh,dt,dm⟩ := sweep R isRow (p ++ q) tr runs good alt ha.2.1 hn.2.1 ur
    (fixed_piece runs f g fp gq apart ext por)
  have off : Apart l r := by
    intro a al ar
    exact apart _ ((lm _).mp al).1 ((rm _).mp ar).1
  have dj : ∀ a ∈ d, a ∉ l ∧ a ∉ r := by
    intro a ad
    obtain ⟨em,_,ne⟩ := (dm a).mp ad
    have never : ¬ (a ∈ l ∨ a ∈ r) := by
      intro ah
      rcases (lr _).mp ah with hm | hm
      · exact ext _ em hm
      · exact ne hm.1 hm.2
    exact ⟨fun e => never (Or.inl e),fun e => never (Or.inr e)⟩
  have dne : d ≠ [] := by
    intro e; rw [e,th] at dh; cases dh
  have link : ∀ a, d.head? = some a →
      SegmentMove isRow R (outgoing S M (f M),M) a := by
    intro a h
    rw [h,th] at dh
    have eq : a.2 = first := Option.some.inj dh
    refine Or.inr ⟨ha.2.2 M a.2 sm (by rw [eq,th]),?_⟩
    intro _ hx
    rw [eq,sf] at hx;contradiction
  have back : ∀ a, d.getLast? = some a →
      SegmentMove isRow R a (outgoing S Z (g Z),Z) := by
    intro a h
    rw [h,tz] at dt
    have eq : a.2 = Z := Option.some.inj dt
    have az := List.mem_of_getLast? h
    have ne := ((dm a).mp az).2.2
    have ze := ext Z (List.mem_of_getLast? tz)
    have zq := qq.last
    have zp := apart.symm _ zq
    have uz := List.mem_append_right p zq
    refine Or.inl ⟨eq,by rw [eq];exact ur Z uz,?_⟩
    rw [eq] at ne
    simpa [tr,chooseTrack,zp,outgoing,ze] using ne uz
  obtain ⟨path,no⟩ := join_three (seg_symm isRow sym) lps rqs da ln dn rn off dj dne link back
  refine ⟨_,path,no,?_⟩
  intro a
  rw [List.mem_append,List.mem_append,List.mem_reverse,or_right_comm,lr,dm]
  constructor
  · intro h
    rcases h with (s | ⟨m,_⟩) | ⟨e,v,_⟩
    · exact ⟨List.mem_append_left _ s,fun _ => sr _ s⟩
    · exact ⟨(on _ m).1,fun _ => ur _ m⟩
    · exact ⟨List.mem_append_right _ e,v⟩
  · rintro ⟨hm,v⟩
    rcases List.mem_append.mp hm with s | e
    · exact Or.inl (Or.inl s)
    · by_cases reserved : a.2 ∈ p ++ q ∧ a.1 = tr a.2
      · exact Or.inl (Or.inr reserved)
      · exact Or.inr ⟨e,v,fun m eq => reserved ⟨m,eq⟩⟩
#print axioms splice_two_physical
end Knuth.Twins

