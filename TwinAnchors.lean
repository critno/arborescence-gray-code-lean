import SpineSeparator
set_option autoImplicit false
namespace Knuth.Twins
open Frontier
universe u
variable {A : Type u} {R : A → A → Prop} {S U : List A} {Y X : A}

structure Plan (R : A → A → Prop) (S U : List A) where
  owner : A → A
  box : A → List A
  use : ∀ y ∈ S, owner y ∈ U ∧ owner y ∈ S
  skip : ∀ y ∉ S, owner y = y
  good : ∀ x ∈ U, (box x).head? = some x ∧ Adjacent R (box x) ∧
    (box x).Nodup ∧ (∀ y, y ∈ box x ↔ owner y = x)

theorem plan_exists [DecidableEq A] (hd : S.head? = some Y) (hy : Y ∈ U)
    (hs : Adjacent R S) (sn : S.Nodup) : Nonempty (Plan R S U) := by
  classical
  let mark := fun x : A => decide (x ∈ U)
  have correct := partitionAnchors_correct mark S
  have first := partitionAnchors_first mark Y S hd (by simp [mark,hy])
  cases e : partitionAnchors mark S with
  | mk pre bs =>
    rw [e] at correct first
    change pre = [] at first
    subst pre
    obtain ⟨eq,anchors⟩ := correct
    simp only [List.nil_append] at eq
    have bn : (bs.flatMap blockRows).Nodup := eq.symm ▸ sn
    have key : (bs.map Prod.fst).Nodup := by
      rw [anchors]
      exact List.filter_sublist.nodup sn
    have unique : ∀ c ∈ bs, ∀ d ∈ bs, c.1 = d.1 → c = d := by
      rw [List.map_eq_flatMap] at key
      intro c hc d hd' e
      exact identify_block bs (fun z => [z.1]) key c.1 c hc d hd'
        List.mem_cons_self (List.mem_singleton.mpr e)
    have witness : ∀ y ∈ S, ∃ c ∈ bs, y ∈ blockRows c := by
      intro y hm
      exact List.mem_flatMap.mp (eq.symm ▸ hm)
    let pick := fun y => if h : y ∈ S then Classical.choose (witness y h) else (y,[])
    have pickOk : ∀ y ∈ S, pick y ∈ bs ∧ y ∈ blockRows (pick y) := by
      intro y hy
      simp only [pick,dif_pos hy]
      exact Classical.choose_spec (witness y hy)
    have use : ∀ y ∈ S, (pick y).1 ∈ U ∧ (pick y).1 ∈ S := by
      intro y hm
      have hit : (pick y).1 ∈ bs.map Prod.fst := List.mem_map.mpr ⟨_,(pickOk y hm).1,rfl⟩
      rw [anchors,List.mem_filter] at hit
      exact ⟨by simpa [mark] using hit.2,hit.1⟩
    have skip : ∀ y ∉ S, pick y = (y,[]) := by
      intro y h
      simp [pick,h]
    refine ⟨⟨fun y => (pick y).1,fun x => blockRows (pick x),use,
      fun y h => congrArg Prod.fst (skip y h),?_⟩⟩
    intro x hx
    dsimp only
    by_cases m : x ∈ S
    · have ex : x ∈ bs.map Prod.fst := by rw [anchors]; simp [mark,m,hx]
      obtain ⟨d,hD,dx⟩ := List.mem_map.mp ex
      have me : x ∈ blockRows d := by simp [blockRows,dx]
      obtain ⟨hC,he⟩ := pickOk x m
      have eqC := identify_block bs blockRows bn x (pick x) hC d hD he me
      have xeq : (pick x).1 = x := (congrArg Prod.fst eqC).trans dx
      have block := block_properties bs blockRows R bn (eq.symm ▸ hs) _ hC
      refine ⟨by simp [blockRows,xeq],block.2,block.1,?_⟩
      intro y
      constructor
      · intro ym
        have sy : y ∈ S := by rw [← eq]; exact List.mem_flatMap.mpr ⟨_,hC,ym⟩
        obtain ⟨hF,hf⟩ := pickOk y sy
        rw [identify_block bs blockRows bn y (pick y) hF (pick x) hC hf ym,xeq]
      · intro he
        by_cases yy : y ∈ S
        · obtain ⟨hF,hf⟩ := pickOk y yy
          rw [← unique _ hF _ hC (he.trans xeq.symm)]
          exact hf
        · rw [skip y yy] at he
          exact (yy ((show y = x from he).symm ▸ m)).elim
    · rw [skip x m]
      refine ⟨rfl,by trivial,by simp [blockRows],?_⟩
      intro y
      change y ∈ [x] ↔ (pick y).1 = x
      rw [List.mem_singleton]
      by_cases yy : y ∈ S
      · exact ⟨fun e => (m (e ▸ yy)).elim,fun e => (m (e ▸ (use y yy).2)).elim⟩
      · rw [skip y yy]

variable [DecidableEq A]
def outgoing (S : List A) (a : A) (b : Bool) : Bool :=
  if a ∈ S then !b else b

def Agrees (S : List A) (f : A → Bool) (x y : A) : Prop :=
  f y = outgoing S x (f x)

theorem assign (S : List A) (p : List A) (nd : p.Nodup) (b : Bool) :
    ∃ f : A → Bool, Adjacent (Agrees S f) p ∧ ∀ a, p.head? = some a → f a = b := by
  induction p generalizing b with
  | nil => exact ⟨fun _ => b,by trivial,fun _ _ => rfl⟩
  | cons a p ih =>
    obtain ⟨na,np⟩ := List.nodup_cons.mp nd
    obtain ⟨f,af,fh⟩ := ih np (outgoing S a b)
    let g := fun y => if y = a then b else f y
    have ga : g a = b := by simp [g]
    have other : ∀ x ∈ p, g x = f x := by
      intro x hm
      have ne : x ≠ a := fun e => na (e ▸ hm)
      simp [g,ne]
    refine ⟨g,?_,fun x hx => (Option.some.inj hx : a = x) ▸ ga⟩
    have rest : Adjacent (Agrees S g) p := by
      rw [← List.map_id p]
      refine adjacent_map_mem id p af ?_
      intro x hx y hy ha
      change g y = outgoing S x (g x)
      rw [other x hx,other y hy]
      exact ha
    cases p with
    | nil => trivial
    | cons c p =>
      refine ⟨?_,rest⟩
      change g c = outgoing S a (g a)
      rw [other c List.mem_cons_self,ga]
      exact fh c rfl

theorem uniform_track (S : List A) (f : A → Bool) (p : List A)
    (ag : Adjacent (Agrees S f) p) (out : ∀ x ∈ p, x ∉ S) :
    ∃ b, ∀ x ∈ p, f x = b := by
  induction p with
  | nil => exact ⟨false,by simp⟩
  | cons a p ih =>
    refine ⟨f a,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with e | hm
    · subst x; rfl
    cases p with
    | nil => cases hm
    | cons c p =>
      obtain ⟨b,h⟩ := ih ag.2 (fun z hz => out z (List.mem_cons_of_mem _ hz))
      have same := ag.1
      change f c = outgoing S a (f a) at same
      rw [outgoing,if_neg (out a List.mem_cons_self)] at same
      exact (h x hm).trans ((h c List.mem_cons_self).symm.trans same)

def piece (m : Plan R S U) (f : A → Bool) (x : A) : List (Bool × A) :=
  if x ∈ S then rungExcursion (f x) (m.box x) else [(f x,x)]

theorem piece_good (m : Plan R S U) (f : A → Bool)
    (sym : ∀ a b, R a b → R b a) (x : A) (hx : x ∈ U) :
    (piece m f x).head? = some (f x,x) ∧
    (piece m f x).getLast? = some (outgoing S x (f x),x) ∧
    Adjacent (ProductMove Ne R) (piece m f x) ∧ (piece m f x).Nodup ∧
    (∀ z : Bool × A, z ∈ piece m f x ↔ m.owner z.2 = x ∧
      (z.2 ∉ S → z.1 = f z.2)) := by
  obtain ⟨hd,ad,no,mem⟩ := m.good x hx
  by_cases h : x ∈ S
  · rw [piece,if_pos h,outgoing,if_pos h]
    refine ⟨by rw [excursion_head,hd];rfl,by rw [excursion_last,hd];rfl,
      excursion_adj R sym _ _ ad,excursion_nodup _ _ no,?_⟩
    intro z
    rw [excursion_mem,mem]
    constructor
    · intro he
      refine ⟨he,?_⟩
      intro ns
      have ze : z.2 = x := (m.skip _ ns).symm.trans he
      exact (ns (ze.symm ▸ h)).elim
    · exact And.left
  · rw [piece,if_neg h,outgoing,if_neg h]
    refine ⟨rfl,rfl,by trivial,by simp,?_⟩
    intro z
    rw [List.mem_singleton]
    constructor
    · intro he
      subst z
      exact ⟨m.skip x h,fun _ => rfl⟩
    · rintro ⟨he,c⟩
      have ns : z.2 ∉ S := fun known => h (he ▸ (m.use _ known).2)
      have ze : z.2 = x := (m.skip _ ns).symm.trans he
      exact Prod.ext ((c ns).trans (congrArg f ze)) ze

theorem spread (m : Plan R S U) (f : A → Bool)
    (sym : ∀ a b, R a b → R b a) (p : List A) (hp : ∀ x ∈ p, x ∈ U)
    (ap : Adjacent R p) (ag : Adjacent (Agrees S f) p) (pn : p.Nodup) :
    let l := p.flatMap (piece m f)
    Adjacent (ProductMove Ne R) l ∧ l.Nodup ∧
    l.head? = p.head?.map (fun x => (f x,x)) ∧
    l.getLast? = p.getLast?.map (fun x => (outgoing S x (f x),x)) ∧
    (∀ z : Bool × A, z ∈ l ↔ m.owner z.2 ∈ p ∧ (z.2 ∉ S → z.1 = f z.2)) := by
  induction p with
  | nil =>
    exact ⟨by trivial,by simp,rfl,rfl,by simp⟩
  | cons x p ih =>
    obtain ⟨hd,tl,ad,nd,mem⟩ := piece_good m f sym x (hp _ List.mem_cons_self)
    have tail : Adjacent R p ∧ Adjacent (Agrees S f) p := by
      cases p with
      | nil => exact ⟨by trivial,by trivial⟩
      | cons y p => exact ⟨ap.2,ag.2⟩
    obtain ⟨na,np⟩ := List.nodup_cons.mp pn
    obtain ⟨ta,tn,th,tt,tm⟩ := ih (fun z hz => hp _ (List.mem_cons_of_mem _ hz))
      tail.1 tail.2 np
    simp only [List.flatMap_cons]
    refine ⟨?_,?_,?_,?_,?_⟩
    · refine adjacent_append _ _ ad ta ?_
      intro a b ha hb
      have ea := Option.some.inj (tl.symm.trans ha)
      subst a
      rw [th] at hb
      cases p with
      | nil => cases hb
      | cons y p =>
        have eb : (f y,y) = b := Option.some.inj hb
        subst b
        exact Or.inr ⟨Eq.symm ag.1,ap.1⟩
    · rw [List.Nodup,List.pairwise_append]
      refine ⟨nd,tn,?_⟩
      intro a ha b hb e
      subst b
      exact na (((mem a).mp ha).1 ▸ ((tm a).mp hb).1)
    · simp [List.head?_append,hd]
    · rw [List.getLast?_append,tl,tt]
      cases p with
      | nil => rfl
      | cons y p =>
        have ne : (y::p).getLast? ≠ none := by simp
        obtain ⟨z,ez⟩ := Option.ne_none_iff_exists'.mp ne
        rw [List.getLast?_cons_cons,ez]
        rfl
    · intro z
      rw [List.mem_append,mem,tm,List.mem_cons,or_and_right]

/-- Lift a simple path through row anchors and contracted outer intervals.
    Each marked row in S absorbs all unused rows up to the next marked row;
    it can belong to either of two paths, independently of physical order. -/
theorem spread_trip (m : Plan R S U)
    (sym : ∀ a b, R a b → R b a) (p : List A) (hp : ∀ x ∈ p, x ∈ U)
    (trip : Trip R Y X p) (pn : p.Nodup) (b : Bool) :
    ∃ (f : A → Bool) (l : List (Bool × A)), Adjacent (Agrees S f) p ∧
      Trip (ProductMove Ne R) (b,Y) (outgoing S X (f X),X) l ∧ l.Nodup ∧
      (∀ z : Bool × A, z ∈ l ↔ m.owner z.2 ∈ p ∧ (z.2 ∉ S → z.1 = f z.2)) := by
  obtain ⟨f,ag,fh⟩ := assign S p pn b
  obtain ⟨a,n,h,t,w⟩ := spread m f sym p hp trip.adj ag pn
  exact ⟨f,_,ag,⟨by rw [h,trip.start];simp [fh Y trip.start],
    by rw [t,trip.finish];rfl,a⟩,n,w⟩

#print axioms plan_exists
#print axioms spread_trip
end Knuth.Twins

