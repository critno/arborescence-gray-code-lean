import TwinAnchors
set_option autoImplicit false
namespace Knuth.Twins
open Frontier
universe u
variable {A : Type u} {R : A → A → Prop} {S p q U : List A}

/-- The projected portions of the two paths. Each later run contains
    at most one interval of either path, in either orientation. -/
def Portions (p q : List A) (runs : List (Bool × List A)) : Prop :=
  ∀ l, (true,l) ∈ runs →
    ∃ v, IntervalRoute l v ∧ (∀ y ∈ l, y ∈ p ++ q ↔ y ∈ v) ∧
      ((∃ a b, p = a ++ v ++ b) ∨ (∃ a b, q = a ++ v ++ b))

def chooseTrack [DecidableEq A] (p : List A) (f g : A → Bool) (a : A) : Bool :=
  if a ∈ p then f a else g a

theorem fixed_piece [DecidableEq A]
    (runs : List (Bool × List A)) (f g : A → Bool)
    (ap : Adjacent (Agrees S f) p) (aq : Adjacent (Agrees S g) q)
    (apart : Apart p q) (ext : Apart (runs.flatMap Prod.snd) S)
    (por : Portions p q runs) :
    ∀ l, (true,l) ∈ runs → ∃ left mid right b, l = left ++ mid ++ right ∧
      (∀ y ∈ l, y ∈ p ++ q ↔ y ∈ mid) ∧ (∀ y ∈ mid, chooseTrack p f g y = b) := by
  intro l hl
  obtain ⟨v,hv,vm,al⟩ := por l hl
  have out : ∀ x ∈ v, x ∉ S := fun x hx =>
    ext x (List.mem_flatMap.mpr ⟨(true,l),hl,interval_mem hv hx⟩)
  obtain ⟨left,mid,right,eq,orient⟩ := hv
  have same : ∀ y, y ∈ v ↔ y ∈ mid := by
    intro y
    rcases orient with e | e
    · rw [e]
    · rw [e,List.mem_reverse]
  suffices ∃ b, ∀ y ∈ v, chooseTrack p f g y = b by
    obtain ⟨b,hb⟩ := this
    exact ⟨left,mid,right,b,eq,fun y hy => (vm y hy).trans (same y),
      fun y hy => hb y ((same y).mpr hy)⟩
  rcases al with ⟨a,b,e⟩ | ⟨a,b,e⟩
  · rw [e] at ap
    have av := (adjacent_append_parts _ _ (adjacent_append_parts _ _ ap).1).2.1
    obtain ⟨i,hi⟩ := uniform_track S f v av out
    refine ⟨i,?_⟩
    intro y hy
    have py : y ∈ p := by rw [e];exact List.mem_append_left _ (List.mem_append_right _ hy)
    simp [chooseTrack,py,hi y hy]
  · rw [e] at aq
    have av := (adjacent_append_parts _ _ (adjacent_append_parts _ _ aq).1).2.1
    obtain ⟨i,hi⟩ := uniform_track S g v av out
    refine ⟨i,?_⟩
    intro y hy
    have qy : y ∈ q := by rw [e];exact List.mem_append_left _ (List.mem_append_right _ hy)
    have py := apart.symm y qy
    simp [chooseTrack,py,hi y hy]

def Allowed (isRow : A → Bool) (U : List A) (track : A → Bool) (z : Bool × A) : Prop :=
  (z.1 = true → isRow z.2 = true) ∧ (z.2 ∈ U → z.1 ≠ track z.2)

theorem make_complement [DecidableEq A]
    (R : A → A → Prop) (isRow : A → Bool) (U : List A) (track : A → Bool)
    (c : Bool × List A) (good : c.2 ≠ [] ∧ ∀ y ∈ c.2, isRow y = c.1)
    (nd : c.2.Nodup) (adj : Adjacent R c.2) (ur : ∀ y ∈ U, isRow y = true)
    (range : c.1 = true → ∃ left mid right b, c.2 = left ++ mid ++ right ∧
      (∀ y ∈ c.2, y ∈ U ↔ y ∈ mid) ∧ (∀ y ∈ mid, track y = b)) :
    ∃ (z : ReserveChunk A) (t : Bool), z.Good isRow R t ∧ z.input = c.2 ∧
      (∀ i, i ∈ z.output ↔ i.2 ∈ c.2 ∧ Allowed isRow U track i) := by
  rcases c with ⟨b,l⟩
  cases b
  · have g := singleChunk_good l isRow R false good.1 nd adj good.2
    refine ⟨_,false,g,rfl,?_⟩
    intro i
    rw [g.2.2.2.2.2.2]
    change i.2 ∈ l ∧ i.1 = false ↔ i.2 ∈ l ∧ Allowed isRow U track i
    constructor
    · rintro ⟨m,h⟩
      have hz := good.2 i.2 m
      exact ⟨m,fun e => by rw [h] at e;contradiction,
        fun u => (Bool.false_ne_true (hz.symm.trans (ur _ u))).elim⟩
    · rintro ⟨m,h,_⟩
      have hz := good.2 i.2 m
      exact ⟨m,by cases e : i.1; rfl;exact (Bool.false_ne_true (hz.symm.trans (h e))).elim⟩
  · dsimp only at range good nd adj
    obtain ⟨left,mid,right,t,e,f,tt⟩ := range rfl
    subst l
    let mark : A → Bool := fun x => decide (x ∈ U)
    have hpt := List.pairwise_append.mp nd
    have hpm := List.pairwise_append.mp hpt.1
    have g : (rowChunk (!t) left mid right).Good isRow R (!t) := by
      refine reservedChunk_good isRow mark R (!t) left mid right nd good.1 adj good.2 ?_ ?_ ?_
      · intro y hy
        have notin : y ∉ U := fun hr => hpm.2.2 y hy y
          ((f y (List.mem_append_left right (List.mem_append_left mid hy))).mp hr) rfl
        simp [mark,notin]
      · intro y hy
        have yes := (f y (List.mem_append_left right (List.mem_append_right left hy))).mpr hy
        simp [mark,yes]
      · intro y hy
        have notin : y ∉ U := fun hr => hpt.2.2 y
          (List.mem_append_right left ((f y (List.mem_append_right (left ++ mid) hy)).mp hr)) y hy rfl
        simp [mark,notin]
    refine ⟨_,!t,g,rfl,?_⟩
    intro i
    rw [g.2.2.2.2.2.2]
    change (i.2 ∈ left ++ mid ++ right ∧ (i.2 ∈ mid → i.1 = !t)) ↔
      i.2 ∈ left ++ mid ++ right ∧ Allowed isRow U track i
    constructor
    · rintro ⟨m,h⟩
      refine ⟨m,fun _ => good.2 _ m,?_⟩
      intro mu
      have mm := (f _ m).mp mu
      rw [h mm,tt _ mm]
      cases t <;> decide
    · rintro ⟨m,_,h⟩
      refine ⟨m,?_⟩
      intro mm
      have ne := h ((f _ m).mpr mm)
      rw [tt _ mm] at ne
      exact Bool.eq_not_of_ne ne

/-- Each later run has its own occupied track. The complementary passes
    can nevertheless be concatenated as row/single boundaries are free. -/
theorem sweep [DecidableEq A] (R : A → A → Prop) (isRow : A → Bool)
    (U : List A) (track : A → Bool) (runs : List (Bool × List A))
    (good : ∀ c ∈ runs, c.2 ≠ [] ∧ ∀ y ∈ c.2, isRow y = c.1)
    (alt : Adjacent Ne (runs.map Prod.fst))
    (adj : Adjacent R (runs.flatMap Prod.snd)) (nd : (runs.flatMap Prod.snd).Nodup)
    (ur : ∀ y ∈ U, isRow y = true)
    (range : ∀ l, (true,l) ∈ runs → ∃ left mid right b, l = left ++ mid ++ right ∧
      (∀ y ∈ l, y ∈ U ↔ y ∈ mid) ∧ (∀ y ∈ mid, track y = b)) :
    ∃ d : List (Bool × A), Adjacent (SegmentMove isRow R) d ∧ d.Nodup ∧
      d.head?.map Prod.snd = (runs.flatMap Prod.snd).head? ∧
      d.getLast?.map Prod.snd = (runs.flatMap Prod.snd).getLast? ∧
      ∀ i, i ∈ d ↔ i.2 ∈ runs.flatMap Prod.snd ∧ Allowed isRow U track i := by
  induction runs with
  | nil =>
    exact ⟨[],by trivial,by simp,rfl,rfl,by simp⟩
  | cons c runs ih =>
    have hn := List.pairwise_append.mp (show (c.2 ++ runs.flatMap Prod.snd).Nodup from nd)
    have ha := adjacent_append_parts c.2 (runs.flatMap Prod.snd) adj
    obtain ⟨z,t,g,zi,zm⟩ := make_complement R isRow U track c (good c List.mem_cons_self)
      hn.1 ha.1 ur (fun h => range c.2 (by rw [← h]; exact List.mem_cons_self))
    have hh := g.2.2.2.1.trans (congrArg List.head? zi)
    have ht := g.2.2.2.2.1.trans (congrArg List.getLast? zi)
    have alt' : Adjacent Ne (runs.map Prod.fst) := by
      cases runs with
      | nil => trivial
      | cons a b => exact alt.2
    obtain ⟨d,da,dn,dh,dt,dm⟩ := ih (fun a ha => good a (List.mem_cons_of_mem _ ha))
      alt' ha.2.1 hn.2.1 (fun l h => range l (List.mem_cons_of_mem _ h))
    rw [List.flatMap_cons]
    refine ⟨z.output ++ d,?_,?_,?_,?_,?_⟩
    · refine adjacent_append _ _ g.2.2.1 da ?_
      intro a b ea eb
      have al : c.2.getLast? = some a.2 := by rw [← ht,ea];rfl
      have bh : (runs.flatMap Prod.snd).head? = some b.2 := by rw [← dh,eb];rfl
      refine Or.inr ⟨ha.2.2 _ _ al bh,?_⟩
      intro ra rb
      have ca := (good c List.mem_cons_self).2 _ (List.mem_of_getLast? al)
      cases runs with
      | nil => cases bh
      | cons k runs =>
        have gk := good k (List.mem_cons_of_mem _ List.mem_cons_self)
        have eh : k.2.head? = some b.2 := by
          rw [List.flatMap_cons,List.head?_append] at bh
          cases ek : k.2.head? with
          | none => exact (gk.1 (List.head?_eq_none_iff.mp ek)).elim
          | some w => simpa [ek] using bh
        have cb := gk.2 _ (List.mem_reverse.mp (List.mem_of_getLast? (by simpa using eh)))
        exact (alt.1 (ca.symm.trans (ra.trans (rb.symm.trans cb)))).elim
    · rw [List.Nodup,List.pairwise_append]
      refine ⟨g.2.1,dn,?_⟩
      intro a ma b mb e
      subst b
      exact hn.2.2 a.2 ((zm _).mp ma).1 a.2 ((dm _).mp mb).1 rfl
    · rw [List.head?_append,Option.map_or',hh,dh,List.head?_append]
    · rw [List.getLast?_append,Option.map_or',ht,dt,List.getLast?_append]
    · intro a
      rw [List.mem_append,zm,dm,List.mem_append,or_and_right]
#print axioms sweep
end Knuth.Twins

