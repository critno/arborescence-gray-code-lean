import ChordSurgery
set_option autoImplicit false
namespace Knuth.Twins
open Frontier
universe u
variable {A : Type u}

def Occupation (V : List A) (f : A → Bool) (D : List A) : Prop :=
    ∃ p m t b, D = p ++ m ++ t ∧ (∀ y ∈ D, y ∈ V ↔ y ∈ m) ∧ (∀ y ∈ m, f y = b)

def Band (V : List A) (D : List A) : Prop :=
    ∃ p m t, D = p ++ m ++ t ∧ (∀ y ∈ D, y ∈ V ↔ y ∈ m)

theorem two_sweep [DecidableEq A] (R : A → A → Prop) (r : A → Bool)
    (V route : List A) (f : A → Bool) (t : Bool)
    (runs : List (Bool × List A))
    (good : ∀ c ∈ runs, c.2 ≠ [] ∧ ∀ y ∈ c.2, r y = c.1)
    (alt : Adjacent Ne (runs.map Prod.fst))
    (adj : Adjacent R (runs.flatMap Prod.snd)) (nd : (runs.flatMap Prod.snd).Nodup)
    (vr : ∀ y ∈ V, r y = true) (rr : ∀ y ∈ route, r y = true)
    (area : ∀ D, (true,D) ∈ runs → Occupation V f D ∧ Band route D ∧
      (Apart V D ∨ Apart route D)) :
    ∃ a : List (Bool × A), Adjacent (SegmentMove r R) a ∧ a.Nodup ∧
      a.head?.map Prod.snd = (runs.flatMap Prod.snd).head? ∧
      a.getLast?.map Prod.snd = (runs.flatMap Prod.snd).getLast? ∧
      ∀ q, q ∈ a ↔ q.2 ∈ runs.flatMap Prod.snd ∧ Allowed r V f q ∧ (q.2 ∈ route → q.1 ≠ t) := by
  let g := fun y => if y ∈ route then t else f y
  have ur : ∀ y ∈ V ++ route, r y = true := fun y m => (List.mem_append.mp m).elim (vr y) (rr y)
  have range : ∀ D, (true,D) ∈ runs → Occupation (V ++ route) g D := by
    intro D h
    obtain ⟨⟨p,m,q,b,e,em,bm⟩,⟨u,v,w,e',ev⟩,d⟩ := area D h
    rcases d with d | d
    · refine ⟨u,v,w,t,e',?_,fun y hy => ?_⟩
      · intro y hy
        rw [List.mem_append,or_iff_right (d.symm _ hy),ev _ hy]
      · have ym : y ∈ D := by rw [e'];exact List.mem_append_left _ (List.mem_append_right _ hy)
        simp [g,(ev _ ym).mpr hy]
    · refine ⟨p,m,q,b,e,?_,fun y hy => ?_⟩
      · intro y hy
        rw [List.mem_append,or_iff_left (d.symm _ hy),em _ hy]
      · have ym : y ∈ D := by rw [e];exact List.mem_append_left _ (List.mem_append_right _ hy)
        simp [g,d.symm _ ym,bm _ hy]
  obtain ⟨a,ad,an,ah,at',am⟩ := sweep R r _ g runs good alt adj nd ur range
  refine ⟨a,ad,an,ah,at',?_⟩
  intro q
  rw [am]
  constructor
  · rintro ⟨m,ok,h⟩
    refine ⟨m,⟨ok,?_⟩,?_⟩
    · intro mv
      obtain ⟨c,hc,mc⟩ := List.mem_flatMap.mp m
      have f : c.1 = true := ((good c hc).2 _ mc).symm.trans (vr _ mv)
      have j : (true,c.2) ∈ runs := by simpa [← f] using hc
      have no : q.2 ∉ route := fun k => (area _ j).2.2.elim (fun d => d _ mv mc) (fun d => d _ k mc)
      simpa [g,no] using h (List.mem_append_left _ mv)
    · intro mr
      simpa [g,mr] using h (List.mem_append_right _ mr)
  · rintro ⟨m,⟨ok,h⟩,k⟩
    refine ⟨m,ok,?_⟩
    intro u
    by_cases e : q.2 ∈ route
    · simpa [g,e] using k e
    · simpa [g,e] using h ((List.mem_append.mp u).resolve_right e)

theorem sweep_detour
    (R : A → A → Prop) (r : A → Bool)
    (L D W V route : List A) (T J K Z : A) (f : A → Bool) (b : Bool)
    (hd : L.head? = some T) (lt : L.getLast? = some J)
    (wh : W.head? = some K) (wt : W.getLast? = some Z)
    (nd : (L ++ D ++ W).Nodup)
    (vp : Trip R Z T route) (vn : route.Nodup)
    (vm : ∀ y ∈ route, y ∈ L ++ D ++ W ∧ r y = true)
    (off : Apart route D) (clean : Apart route V)
    (a c : List (Bool × A))
    (aa : Adjacent (SegmentMove r R) a) (an : a.Nodup)
    (ah : a.head?.map Prod.snd = L.head?) (at' : a.getLast?.map Prod.snd = L.getLast?)
    (am : ∀ q, q ∈ a ↔ q.2 ∈ L ∧ Allowed r V f q ∧ (q.2 ∈ route → q.1 ≠ !b))
    (ca : Adjacent (SegmentMove r R) c) (cn : c.Nodup)
    (ch : c.head?.map Prod.snd = W.head?) (ct : c.getLast?.map Prod.snd = W.getLast?)
    (cm : ∀ q, q ∈ c ↔ q.2 ∈ W ∧ Allowed r V f q ∧ (q.2 ∈ route → q.1 ≠ !b)) :
    ∃ j k d, Trip (SegmentMove r R) (b,T) (j,J) a ∧
      Trip (SegmentMove r R) (k,K) (!b,T) d ∧ (a ++ d).Nodup ∧
      ∀ q, q ∈ a ++ d ↔ q.2 ∈ L ++ D ++ W ∧ q.2 ∉ D ∧ Allowed r V f q := by
  obtain ⟨i,ih⟩ := projected (ah.trans hd)
  obtain ⟨j,jt⟩ := projected (at'.trans lt)
  obtain ⟨k,kh⟩ := projected (ch.trans wh)
  obtain ⟨e,et⟩ := projected (ct.trans wt)
  have n := List.pairwise_append.mp nd
  have n₁ := List.pairwise_append.mp n.1
  have tm : (i,T) ∈ a := List.mem_reverse.mp (List.mem_of_getLast? (by simpa only [List.getLast?_reverse] using ih))
  have ib : i ≠ !b := ((am _).mp tm).2.2 vp.last
  have ie : i = b := by simpa using Bool.eq_not_of_ne ib
  subst i
  have eq : e ≠ !b := ((cm _).mp (List.mem_of_getLast? et)).2.2 vp.first
  have edge : SegmentMove r R (e,Z) (!b,Z) := Or.inl ⟨rfl,(vm Z vp.first).2,eq⟩
  have cp : Trip (SegmentMove r R) (k,K) (e,Z) c := ⟨kh,et,ca⟩
  refine ⟨j,k,_,⟨ih,jt,aa⟩,trip_append cp (straight_trip r vp (!b)) edge,?_,?_⟩
  · rw [List.Nodup,List.pairwise_append,List.pairwise_append]
    refine ⟨an,⟨cn,straight_nodup (!b) vn,?_⟩,?_⟩
    · intro p hp q hq e;subst q
      have md := (mem_straight (!b) p route).mp hq
      exact ((cm _).mp hp).2.2 md.2 md.1
    · intro p hp q hq e;subst q
      have m := (am _).mp hp
      rcases List.mem_append.mp hq with c | d
      · exact n.2.2 _ (List.mem_append_left D m.1) _ ((cm _).mp c).1 rfl
      · have md := (mem_straight (!b) p route).mp d
        exact m.2.2 md.2 md.1
  · intro q
    rw [List.mem_append,List.mem_append,am,cm,mem_straight]
    constructor
    · rintro (⟨m,v,_⟩ | ⟨m,v,_⟩ | ⟨e,m⟩)
      · exact ⟨List.mem_append_left W (List.mem_append_left D m),fun h => n₁.2.2 _ m _ h rfl,v⟩
      · exact ⟨List.mem_append_right _ m,fun h => n.2.2 _ (List.mem_append_right L h) _ m rfl,v⟩
      · exact ⟨(vm _ m).1,off _ m,fun _ => (vm _ m).2,fun mv => (clean _ m mv).elim⟩
    · rintro ⟨m,ne,v⟩
      by_cases reserved : q.1 = !b ∧ q.2 ∈ route
      · exact Or.inr (Or.inr reserved)
      have ok : q.2 ∈ route → q.1 ≠ !b := fun m eq => reserved ⟨eq,m⟩
      rcases List.mem_append.mp m with lm | wm
      · exact Or.inl ⟨(List.mem_append.mp lm).resolve_right ne,v,ok⟩
      · exact Or.inr (Or.inl ⟨wm,v,ok⟩)

#print axioms sweep_detour
#print axioms two_sweep
end Knuth.Twins

