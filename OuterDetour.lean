import DoubleSweep
set_option autoImplicit false
namespace Knuth.Twins
open Frontier
universe u
variable {A : Type u}

def Marked (V route : List A) (f : A → Bool) (runs : List (Bool × List A)) : Prop :=
  ∀ D, (true,D) ∈ runs → Occupation V f D ∧ Band route D ∧ (Apart V D ∨ Apart route D)

/-- Place the two ends of the open detour on the prescribed copies of T.
    The path of occupied outer rows V and the separate route from Z need
    not have any prescribed relative order along the physical path. -/
theorem build_gap [DecidableEq A]
    (R : A → A → Prop) (r : A → Bool)
    (Q H D V route : List A) (T J K F M Z : A)
    (f : A → Bool) (arms : List (Bool × A))
    (L W : List (Bool × List A)) (g : L.flatMap Prod.snd ++ D ++ W.flatMap Prod.snd = H)
    (gl : ∀ c ∈ L, c.2 ≠ [] ∧ ∀ y ∈ c.2, r y = c.1)
    (gw : ∀ c ∈ W, c.2 ≠ [] ∧ ∀ y ∈ c.2, r y = c.1)
    (al : Adjacent Ne (L.map Prod.fst)) (aw : Adjacent Ne (W.map Prod.fst))
    (ad : Adjacent R H) (nd : H.Nodup)
    (lh : (L.flatMap Prod.snd).head? = some T) (lt : (L.flatMap Prod.snd).getLast? = some J)
    (wh : (W.flatMap Prod.snd).head? = some K) (wt : (W.flatMap Prod.snd).getLast? = some Z)
    (fh : D.head? = some F) (mt : D.getLast? = some M) (sj : r J = false) (sk : r K = false)
    (vp : Trip R Z T route) (vn : route.Nodup) (vm : ∀ y ∈ route, y ∈ H ∧ r y = true)
    (off : Apart route D) (clean : Apart route V) (vr : ∀ y ∈ V, r y = true)
    (ml : Marked V route f L) (mw : Marked V route f W)
    (shared : ∀ z ∈ arms, z.2 ∈ H → Allowed r V f z → z.2 = T)
    (full : ∀ z, z ∈ arms ∨ (z.2 ∈ H ∧ z.2 ∉ D ∧ Allowed r V f z) ↔
      z.2 ∈ Q ∧ z.2 ∉ D ∧ (z.1 = true → r z.2 = true)) :
    GapDetour R r Q D T F M arms := by
  subst H
  intro b
  have ar := adjacent_append_parts _ _ ad
  have ar' := adjacent_append_parts _ _ ar.1
  have nr := List.pairwise_append.mp nd
  have rr : ∀ y ∈ route, r y = true := fun y m => (vm _ m).2
  obtain ⟨a,aa,an,ah,at',am⟩ := two_sweep R r V route f (!b) L gl al ar'.1
    (List.pairwise_append.mp nr.1).1 vr rr ml
  obtain ⟨c,ca,cn,ch,ct,cm⟩ := two_sweep R r V route f (!b) W gw aw ar.2.1 nr.2.1 vr rr mw
  obtain ⟨j,k,d,pa,pd,no,mem⟩ := sweep_detour R r _ D _ V route T J K Z f b lh lt wh wt nd
    vp vn vm off clean a c aa an ah at' am ca cn ch ct cm
  have jm := ar'.2.2 J F lt fh
  have mk := ar.2.2 M K (by rw [List.getLast?_append,mt];rfl) wh
  refine ⟨a,d,_,_,pa,pd,?_,?_,no,?_,?_⟩
  · exact fun i => Or.inr ⟨jm,fun e => (Bool.false_ne_true (sj.symm.trans e)).elim⟩
  · exact fun i => Or.inr ⟨mk,fun _ e => (Bool.false_ne_true (sk.symm.trans e)).elim⟩
  · intro z h m
    exact shared _ h ((mem _).mp m).1 ((mem _).mp m).2.2
  · intro z; rw [mem,full]

theorem last_sign {r : A → Bool} {runs : List (Bool × List A)} {y : A}
    (good : ∀ c ∈ runs, c.2 ≠ [] ∧ ∀ x ∈ c.2, r x = c.1)
    (h : (runs.flatMap Prod.snd).getLast? = some y) :
    (runs.map Prod.fst).getLast? = some (r y) := by
  obtain ⟨c,ct⟩ := Option.ne_none_iff_exists'.mp
    (show runs.getLast? ≠ none from fun e => by rw [List.getLast?_eq_none_iff.mp e] at h;cases h)
  have gc := good c (List.mem_of_getLast? ct)
  obtain ⟨p,eq⟩ := List.getLast?_eq_some_iff.mp ct
  rw [List.getLast?_map,ct]
  rw [eq,List.flatMap_append,List.flatMap_singleton] at h
  obtain ⟨x,xh⟩ := Option.ne_none_iff_exists'.mp
    (show c.2.head? ≠ none from fun e => gc.1 (List.head?_eq_none_iff.mp e))
  rw [gc.2 _ (List.mem_of_getLast? (last_nonempty h xh))]
  rfl

theorem first_sign {r : A → Bool} {runs : List (Bool × List A)} {y : A}
    (good : ∀ c ∈ runs, c.2 ≠ [] ∧ ∀ x ∈ c.2, r x = c.1)
    (h : (runs.flatMap Prod.snd).head? = some y) :
    (runs.map Prod.fst).head? = some (r y) := by
  cases runs with
  | nil => cases h
  | cons c l =>
    have gc := good c List.mem_cons_self
    rw [List.flatMap_cons,List.head?_append] at h
    obtain ⟨x,xh⟩ := Option.ne_none_iff_exists'.mp
      (show c.2.head? ≠ none from fun e => gc.1 (List.head?_eq_none_iff.mp e))
    rw [xh] at h
    have eq : x = y := Option.some.inj h
    subst y
    have m : x ∈ c.2 := List.mem_reverse.mp (List.mem_of_getLast? (by rw [List.getLast?_reverse,xh]))
    rw [gc.2 _ m]
    rfl

theorem tail_exterior [DecidableEq A]
    (R : A → A → Prop) (r : A → Bool)
    (Q H D V route : List A) (T F M Z : A)
    (f : A → Bool) (arms : List (Bool × A))
    (runs : List (Bool × List A)) (g : runs.flatMap Prod.snd = H)
    (good : ∀ c ∈ runs, c.2 ≠ [] ∧ ∀ y ∈ c.2, r y = c.1)
    (alt : Adjacent Ne (runs.map Prod.fst))
    (ad : Adjacent R H) (nd : H.Nodup)
    (hd : H.head? = some T) (tl : H.getLast? = some Z)
    (hd' : (true,D) ∈ runs) (fh : D.head? = some F) (mt : D.getLast? = some M)
    (vp : Trip R Z T route) (vn : route.Nodup) (vm : ∀ y ∈ route, y ∈ H ∧ r y = true)
    (off : Apart route D) (clean : Apart route V) (vr : ∀ y ∈ V, r y = true)
    (marked : Marked V route f runs)
    (shared : ∀ z ∈ arms, z.2 ∈ H → Allowed r V f z → z.2 = T)
    (full : ∀ z, z ∈ arms ∨ (z.2 ∈ H ∧ z.2 ∉ D ∧ Allowed r V f z) ↔
      z.2 ∈ Q ∧ z.2 ∉ D ∧ (z.1 = true → r z.2 = true)) :
    GapDetour R r Q D T F M arms := by
  obtain ⟨L,W,e⟩ := split_point _ _ hd'
  subst runs
  have flat : L.flatMap Prod.snd ++ D ++ W.flatMap Prod.snd = H := by
    simpa only [List.flatMap_append,List.flatMap_cons,List.append_assoc] using g
  have hL : (L.flatMap Prod.snd).head? = some T := by
    rw [← flat,List.head?_append,List.head?_append,fh] at hd
    cases h : (L.flatMap Prod.snd).head? with
    | none =>
      rw [h] at hd
      have x : F = T := Option.some.inj hd
      exact (off _ vp.last (x ▸ List.mem_reverse.mp (List.mem_of_getLast? (by rw [List.getLast?_reverse,fh])))).elim
    | some a => simpa [h] using hd
  have hW : (W.flatMap Prod.snd).getLast? = some Z := by
    rw [← flat,List.getLast?_append,List.getLast?_append,mt] at tl
    cases h : (W.flatMap Prod.snd).getLast? with
    | none =>
      rw [h] at tl
      have x : M = Z := Option.some.inj tl
      exact (off _ vp.first (x ▸ List.mem_of_getLast? mt)).elim
    | some a => simpa [h] using tl
  obtain ⟨J,lt⟩ := Option.ne_none_iff_exists'.mp (show (L.flatMap Prod.snd).getLast? ≠ none from
    fun e => by rw [List.getLast?_eq_none_iff.mp e] at hL;cases hL)
  obtain ⟨K,wh⟩ := Option.ne_none_iff_exists'.mp (show (W.flatMap Prod.snd).head? ≠ none from
    fun e => by rw [List.head?_eq_none_iff.mp e] at hW;cases hW)
  rw [List.map_append,List.map_cons] at alt
  have parts := adjacent_append_parts (L.map Prod.fst) (true::(W.map Prod.fst)) alt
  have parts' := adjacent_append_parts [true] (W.map Prod.fst) parts.2.1
  have gl : ∀ c ∈ L, c.2 ≠ [] ∧ ∀ y ∈ c.2, r y = c.1 :=
    fun c m => good _ (List.mem_append_left _ m)
  have gw : ∀ c ∈ W, c.2 ≠ [] ∧ ∀ y ∈ c.2, r y = c.1 :=
    fun c m => good _ (List.mem_append_right _ (List.mem_cons_of_mem _ m))
  have sj : r J = false := Bool.eq_false_iff.mpr (parts.2.2 _ _ (last_sign gl lt) rfl)
  have sk : r K = false := Bool.eq_false_iff.mpr (Ne.symm (parts'.2.2 _ _ rfl (first_sign gw wh)))
  exact build_gap R r Q H D V route T J K F M Z f arms L W flat gl gw parts.1 parts'.2.1
    ad nd hL lt wh hW fh mt sj sk vp vn vm off clean vr
    (fun d m => marked d (List.mem_append_left _ m))
    (fun d m => marked d (List.mem_append_right _ (List.mem_cons_of_mem _ m))) shared full

#print axioms tail_exterior
end Knuth.Twins

