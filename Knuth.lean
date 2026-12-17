import Std

set_option autoImplicit false

namespace Knuth

universe u v
variable {V : Type u} {E : Type v}

/-- Arcs are identified by elements of E, not by endpoint pairs. -/
structure Digraph (V : Type u) (E : Type v) where
  tail : E → V
  head : E → V

variable (G : Digraph V E) (r : V)

/-- Exactly one incoming arc per nonroot vertex, and none at the root. -/
abbrev ParentMap := (x : {x : V // x ≠ r}) → {e : E // G.head e = x.val}

/-- Parent function extended by a self-loop at the root purely for iteration. -/
def parent [DecidableEq V] (a : ParentMap G r) (x : V) : V :=
  if hx : x = r then r else G.tail (a ⟨x, hx⟩).val

def climb [DecidableEq V] (a : ParentMap G r) : Nat → V → V
  | 0, x => x
  | n + 1, x => climb a n (parent G r a x)

def Valid [DecidableEq V] (a : ParentMap G r) : Prop :=
  ∀ x, ∃ n, climb G r a n x = r

def Chosen (a : ParentMap G r) (e : E) : Prop :=
  ∃ x : {x : V // x ≠ r}, (a x).val = e

/-- Directed walks along selected arcs; chosen arcs cannot enter the root. -/
inductive Reach (a : ParentMap G r) : V → Prop where
  | root : Reach a r
  | step (x : {x : V // x ≠ r}) :
      Reach a (G.tail (a x).val) → Reach a x.val

theorem chosen_head_ne (a : ParentMap G r) {e : E}
    (h : Chosen G r a e) : G.head e ≠ r := by
  obtain ⟨x, rfl⟩ := h
  simpa only [(a x).property] using x.property

theorem parent_eq_tail [DecidableEq V] (a : ParentMap G r)
    (x : {x : V // x ≠ r}) : parent G r a x.val = G.tail (a x).val := by
  rcases x with ⟨x, hx⟩
  simp [parent, hx]

theorem reach_of_climb [DecidableEq V] (a : ParentMap G r) (n : Nat)
    (x : V) (h : climb G r a n x = r) : Reach G r a x := by
  induction n generalizing x with
  | zero =>
      change x = r at h
      subst x
      exact .root
  | succ n ih =>
      by_cases hx : x = r
      · subst x
        exact .root
      · refine .step ⟨x, hx⟩ ?_
        apply ih
        simpa only [climb, parent_eq_tail G r a ⟨x, hx⟩] using h

theorem climb_of_reach [DecidableEq V] (a : ParentMap G r) (x : V)
    (h : Reach G r a x) : ∃ n, climb G r a n x = r := by
  induction h with
  | root => exact ⟨0, rfl⟩
  | step x h ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, by simpa only [climb, parent_eq_tail G r a x] using hn⟩

theorem valid_iff_reach [DecidableEq V] (a : ParentMap G r) :
    Valid G r a ↔ ∀ x, Reach G r a x := by
  constructor
  · intro h x
    obtain ⟨n, hn⟩ := h x
    exact reach_of_climb G r a n x hn
  · intro h x
    exact climb_of_reach G r a x (h x)

theorem reach_of_rank [DecidableEq V] (a : ParentMap G r) (d : V → Nat)
    (h : ∀ e, d (G.tail e) < d (G.head e)) (x : V) : Reach G r a x := by
  by_cases hx : x = r
  · subst x
    exact .root
  · exact .step ⟨x, hx⟩ (reach_of_rank a d h (G.tail (a ⟨x, hx⟩).val))
termination_by d x
decreasing_by
  simpa only [(a ⟨x, hx⟩).property] using h (a ⟨x, hx⟩).val

/-- In a topologically ranked DAG, all incoming-arc choices are feasible. -/
theorem valid_of_rank [DecidableEq V] (a : ParentMap G r) (d : V → Nat)
    (h : ∀ e, d (G.tail e) < d (G.head e)) : Valid G r a :=
  (valid_iff_reach G r a).2 fun x => reach_of_rank G r a d h x

/-- A same-head exchange compares arc identities, including parallel arcs. -/
def Exchange (a b : ParentMap G r) : Prop :=
  ∃ x, (a x).val ≠ (b x).val ∧
    ∀ y, y ≠ x → (a y).val = (b y).val

theorem exchange_symm {a b : ParentMap G r} (h : Exchange G r a b) :
    Exchange G r b a := by
  obtain ⟨x, hx, hy⟩ := h
  exact ⟨x, Ne.symm hx, fun y hne => (hy y hne).symm⟩

def replace [DecidableEq V] (a : ParentMap G r)
    (x : {x : V // x ≠ r}) (e : {e : E // G.head e = x.val}) : ParentMap G r :=
  fun y => if h : y = x then h.symm ▸ e else a y

theorem exchange_replace [DecidableEq V] (a : ParentMap G r)
    (x : {x : V // x ≠ r}) (e : {e : E // G.head e = x.val})
    (h : (a x).val ≠ e.val) : Exchange G r a (replace G r a x e) := by
  exact ⟨x, by simpa [replace] using h, fun y hne => by simp [replace, hne]⟩

/-- Root reachability via selected edges expressed using explicit arc identities. -/
inductive ArcReach (a : ParentMap G r) : V → Prop where
  | root : ArcReach a r
  | step (e : E) : Chosen G r a e → ArcReach a (G.tail e) → ArcReach a (G.head e)

theorem reach_iff_arcReach (a : ParentMap G r) (x : V) :
    Reach G r a x ↔ ArcReach G r a x := by
  constructor
  · intro h
    induction h with
    | root => exact .root
    | step y hy ih =>
        simpa only [(a y).property] using
          (ArcReach.step (a y).val ⟨y, rfl⟩ ih : ArcReach G r a (G.head (a y).val))
  · intro h
    induction h with
    | root => exact .root
    | step e h he ih =>
        obtain ⟨y, rfl⟩ := h
        simpa only [(a y).property] using
          (Reach.step y ih : Reach G r a y.val)

/-- A root-to-vertex route that does not visit cut. -/
inductive Avoid (a : ParentMap G r) (cut : {x : V // x ≠ r}) : V → Prop where
  | root : Avoid a cut r
  | step (x : {x : V // x ≠ r}) :
      x ≠ cut → Avoid a cut (G.tail (a x).val) → Avoid a cut x.val

theorem reach_replace_of_avoid [DecidableEq V] (a : ParentMap G r)
    (cut : {x : V // x ≠ r}) (e : {e : E // G.head e = cut.val}) (z : V)
    (hz : Avoid G r a cut z) : Reach G r (replace G r a cut e) z := by
  induction hz with
  | root => exact .root
  | step x hne hz ih =>
      exact .step x (by simpa [replace, hne] using ih)

theorem reach_replace_of_cut [DecidableEq V] (a : ParentMap G r)
    (cut : {x : V // x ≠ r}) (e : {e : E // G.head e = cut.val})
    (hc : Reach G r (replace G r a cut e) cut.val)
    (z : V) (hz : Reach G r a z) :
    Reach G r (replace G r a cut e) z := by
  induction hz with
  | root => exact .root
  | step x hz ih =>
      by_cases h : x = cut
      · subst x
        exact hc
      · exact .step x (by simpa [replace, h] using ih)

/-- Reparenting below cut is valid when the new parent has a route avoiding cut. -/
theorem valid_replace_of_avoid [DecidableEq V] (a : ParentMap G r)
    (cut : {x : V // x ≠ r}) (e : {e : E // G.head e = cut.val})
    (ha : Valid G r a) (h : Avoid G r a cut (G.tail e.val)) :
    Valid G r (replace G r a cut e) := by
  apply (valid_iff_reach G r _).2
  intro z
  apply reach_replace_of_cut G r a cut e _ z ((valid_iff_reach G r a).1 ha z)
  exact .step cut (by simpa [replace] using reach_replace_of_avoid G r a cut e _ h)

/-- The length of the unique root route. -/
inductive Depth (a : ParentMap G r) : V → Nat → Prop where
  | root : Depth a r 0
  | step (x : {x : V // x ≠ r}) {n : Nat} :
      Depth a (G.tail (a x).val) n → Depth a x.val (n + 1)

theorem depth_of_reach (a : ParentMap G r) {x : V}
    (h : Reach G r a x) : ∃ k, Depth G r a x k := by
  induction h with
  | root => exact ⟨0, .root⟩
  | step y hy ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, .step y hk⟩

theorem depth_view (a : ParentMap G r) {x : V} {k : Nat}
    (h : Depth G r a x k) :
    (x = r ∧ k = 0) ∨
      ∃ (y : {x : V // x ≠ r}) (n : Nat), y.val = x ∧ k = n + 1 ∧
        Depth G r a (G.tail (a y).val) n := by
  cases h with
  | root => exact Or.inl ⟨rfl, rfl⟩
  | @step y n h => exact Or.inr ⟨y, n, rfl, rfl, h⟩

theorem depth_unique (a : ParentMap G r) {x : V} {j k : Nat}
    (hj : Depth G r a x j) (hk : Depth G r a x k) : j = k := by
  induction hj generalizing k with
  | root =>
      rcases depth_view G r a hk with h | ⟨y, n, eq, _, _⟩
      · exact h.2.symm
      · exact (y.property eq).elim
  | @step y j hy ih =>
      rcases depth_view G r a hk with h | ⟨z, n, eq, he, hz⟩
      · exact (y.property h.1).elim
      · have e : z = y := Subtype.ext eq
        subst z
        rw [he, ih hz]

theorem depth_below_cut_avoids [DecidableEq V] (a : ParentMap G r)
    (cut : {x : V // x ≠ r}) (e : {e : E // G.head e = cut.val})
    {z : V} {j k : Nat}
    (hz : Depth G r (replace G r a cut e) z j)
    (hc : Depth G r (replace G r a cut e) cut.val k)
    (lt : j < k) : Avoid G r a cut z := by
  induction hz with
  | root => exact .root
  | @step x j hx ih =>
      have hn : x ≠ cut := by
        intro eq
        subst x
        have hk : j + 1 = k := depth_unique G r _ (.step cut hx) hc
        omega
      exact .step x hn (by simpa [replace, hn] using ih (by omega))

/-- Exact safe-exchange test: a new parent cannot lie below the moved vertex. -/
theorem valid_replace_iff_avoid [DecidableEq V] (a : ParentMap G r)
    (cut : {x : V // x ≠ r}) (e : {e : E // G.head e = cut.val})
    (ha : Valid G r a) :
    Valid G r (replace G r a cut e) ↔ Avoid G r a cut (G.tail e.val) := by
  constructor
  · intro hv
    obtain ⟨k, hk⟩ := depth_of_reach G r _
      ((valid_iff_reach G r _).1 hv (G.tail e.val))
    have hc : Depth G r (replace G r a cut e) cut.val (k + 1) :=
      .step cut (by simpa [replace] using hk)
    exact depth_below_cut_avoids G r a cut e hk hc (Nat.lt_succ_self k)
  · exact valid_replace_of_avoid G r a cut e ha


/-- A walk with explicitly identified arcs. -/
inductive Walk : V → V → List E → Prop where
  | nil (x : V) : Walk x x []
  | cons (e : E) {y : V} {es : List E} :
      Walk (G.head e) y es → Walk (G.tail e) y (e :: es)

def RootPath (es : List E) : Prop :=
  ∃ y, Walk G r y es ∧ ((es.map G.tail) ++ [y]).Nodup

def Extends (a : ParentMap G r) (es : List E) : Prop :=
  ∀ e ∈ es, Chosen G r a e

/-- Consecutive entries obey R. -/
def Adjacent {A : Type u} (R : A → A → Prop) : List A → Prop
  | [] => True
  | a :: tail =>
      match tail with
      | [] => True
      | b :: more => R a b ∧ Adjacent R (b :: more)

section Snake

variable {A : Type u} {B : Type v}

theorem adjacent_map {R : A → A → Prop} {S : B → B → Prop}
    (f : A → B) (h : ∀ a b, R a b → S (f a) (f b)) (l : List A)
    (hl : Adjacent R l) : Adjacent S (l.map f) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
      cases l with
      | nil => trivial
      | cons b t =>
          exact ⟨h a b hl.1, ih hl.2⟩

theorem adjacent_append {R : A → A → Prop} (l t : List A)
    (hl : Adjacent R l) (ht : Adjacent R t)
    (join : ∀ a b, l.getLast? = some a → t.head? = some b → R a b) :
    Adjacent R (l ++ t) := by
  induction l with
  | nil => exact ht
  | cons x q ih =>
      cases q with
      | nil =>
          cases t with
          | nil => trivial
          | cons y ys => exact ⟨join x y rfl rfl, ht⟩
      | cons y ys =>
          refine ⟨hl.1, ih hl.2 ?_⟩
          intro a b ha hb
          exact join a b ha hb

theorem adjacent_reverse {R : A → A → Prop}
    (symm : ∀ a b, R a b → R b a) (l : List A) (h : Adjacent R l) :
    Adjacent R l.reverse := by
  induction l with
  | nil => trivial
  | cons a l ih =>
      cases l with
      | nil => trivial
      | cons b t =>
          rw [List.reverse_cons]
          apply adjacent_append _ _ (ih h.2) (by trivial)
          intro x y hx hy
          simp only [List.getLast?_reverse, List.head?_cons, Option.some.injEq] at hx hy
          subst x
          subst y
          exact symm a b h.1

/-- A product move changes a single coordinate along its factor relation. -/
def ProductMove (R : A → A → Prop) (S : B → B → Prop) (p q : A × B) : Prop :=
  (R p.1 q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ S p.2 q.2)

/-- Run forward on the first row, backward on the next, and so on. -/
def snake : List A → List B → List (A × B)
  | [], _ => []
  | a :: l, t => t.map (fun b => (a, b)) ++ snake l t.reverse

theorem mem_snake (p : A × B) (l : List A) (t : List B) :
    p ∈ snake l t ↔ p.1 ∈ l ∧ p.2 ∈ t := by
  induction l generalizing t with
  | nil => simp [snake]
  | cons a l ih =>
      cases p with
      | mk x y =>
          simp only [snake, List.mem_append, List.mem_map, ih, List.mem_reverse,
            List.mem_cons, Prod.mk.injEq]
          constructor
          · intro h
            cases h with
            | inl h =>
                obtain ⟨v, hv, he, hvy⟩ := h
                exact ⟨Or.inl he.symm, hvy ▸ hv⟩
            | inr h => exact ⟨Or.inr h.1, h.2⟩
          · intro h
            cases h.1 with
            | inl he => exact Or.inl ⟨y, h.2, he.symm, rfl⟩
            | inr hl => exact Or.inr ⟨hl, h.2⟩

theorem nodup_snake (l : List A) (t : List B)
    (hl : l.Nodup) (ht : t.Nodup) : (snake l t).Nodup := by
  induction l generalizing t with
  | nil => simp [snake]
  | cons a l ih =>
      rw [List.nodup_cons] at hl
      change List.Pairwise (fun a b => a ≠ b) ((t.map fun b => (a, b)) ++ snake l t.reverse)
      rw [List.pairwise_append]
      refine ⟨?_, ih _ hl.2 (List.pairwise_reverse.mpr (ht.imp fun h => Ne.symm h)), ?_⟩
      · rw [List.pairwise_map]
        exact ht.imp fun h he => h (congrArg Prod.snd he)
      · intro x hx y hy he
        subst y
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
        exact hl.1 ((mem_snake _ _ _).1 hy).1

@[simp] theorem snake_head (a : A) (l : List A) (b : B) (t : List B) :
    (snake (a :: l) (b :: t)).head? = some (a, b) := by
  simp [snake]

theorem adjacent_snake {R : A → A → Prop} {S : B → B → Prop}
    (symmS : ∀ a b, S a b → S b a)
    (l : List A) (t : List B)
    (hl : Adjacent R l) (ht : Adjacent S t) :
    Adjacent (ProductMove R S) (snake l t) := by
  induction l generalizing t with
  | nil => trivial
  | cons a l ih =>
      cases t with
      | nil =>
          change Adjacent (ProductMove R S) (snake (a :: l) [])
          have h : ∀ xs : List A, snake xs ([] : List B) = [] := by
            intro xs
            induction xs with
            | nil => rfl
            | cons x xs ih => simpa [snake] using ih
          rw [h]
          trivial
      | cons b t =>
          have hrow : Adjacent (ProductMove R S) ((b :: t).map (fun z => (a, z))) :=
            adjacent_map (S := ProductMove R S) (fun z => (a, z)) (fun _ _ h => Or.inr ⟨rfl, h⟩) _ ht
          cases l with
          | nil => simpa [snake] using hrow
          | cons c l =>
              change Adjacent (ProductMove R S)
                (((b :: t).map (fun z => (a, z))) ++ snake (c :: l) (b :: t).reverse)
              have hrev := adjacent_reverse symmS _ ht
              refine adjacent_append _ _ hrow (ih _ hl.2 hrev) ?_
              intro p q hp hq
              cases hr : (b :: t).reverse with
              | nil => simp at hr
              | cons z u =>
                  have hz : (b :: t).getLast? = some z := by
                    rw [List.getLast?_eq_head?_reverse, hr]
                    rfl
                  rw [List.getLast?_map, hz] at hp
                  have pp : (a, z) = p := Option.some.inj hp
                  rw [hr, snake_head] at hq
                  have qp : (c, z) = q := Option.some.inj hq
                  subst p
                  subst q
                  exact Or.inl ⟨hl.1, rfl⟩

end Snake

section FinProducts

/-- A listing of all finite choices and its selected first entry. -/
def CompleteFrom {A : Type u} (a : A) (l : List A) : Prop :=
  l.Nodup ∧ (∀ x, x ∈ l) ∧ l.head? = some a

def CoordMove {n : Nat} {C : Fin n → Type u}
    (a b : (i : Fin n) → C i) : Prop :=
  ∃ x, a x ≠ b x ∧ ∀ y, y ≠ x → a y = b y

theorem coordMove_symm {n : Nat} {C : Fin n → Type u}
    (a b : (i : Fin n) → C i) : CoordMove a b → CoordMove b a := by
  intro h
  obtain ⟨i, hi, hj⟩ := h
  exact ⟨i, Ne.symm hi, fun j h => (hj j h).symm⟩

def finCons {n : Nat} {C : Fin (n + 1) → Type u}
    (p : C 0 × ((i : Fin n) → C i.succ)) : (i : Fin (n + 1)) → C i :=
  Fin.cases p.1 p.2

@[simp] theorem finCons_zero {n : Nat} {C : Fin (n + 1) → Type u}
    (p : C 0 × ((i : Fin n) → C i.succ)) : finCons p 0 = p.1 := by
  simp [finCons]

@[simp] theorem finCons_succ {n : Nat} {C : Fin (n + 1) → Type u}
    (p : C 0 × ((i : Fin n) → C i.succ)) (i : Fin n) : finCons p i.succ = p.2 i := by
  simp [finCons]

theorem finCons_eta {n : Nat} {C : Fin (n + 1) → Type u}
    (p : (i : Fin (n + 1)) → C i) :
    finCons (p 0, fun i => p i.succ) = p := by
  funext i
  exact Fin.cases (finCons_zero _) (fun j => finCons_succ _ j) i

theorem finCons_inj {n : Nat} {C : Fin (n + 1) → Type u}
    {p q : C 0 × ((i : Fin n) → C i.succ)}
    (h : finCons p = finCons q) : p = q := by
  apply Prod.ext
  · simpa only [finCons_zero] using congrFun h 0
  · funext i
    simpa only [finCons_succ] using congrFun h i.succ

theorem coordMove_finCons {n : Nat} {C : Fin (n + 1) → Type u}
    (p q : C 0 × ((i : Fin n) → C i.succ))
    (h : ProductMove Ne CoordMove p q) :
    CoordMove (finCons p) (finCons q) := by
  cases h with
  | inl h =>
      refine ⟨0, ?_, ?_⟩
      · simpa only [finCons_zero] using h.1
      · intro y hy
        obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero hy
        simpa only [finCons_succ] using congrFun h.2 j
  | inr h =>
      obtain ⟨j, hj, hk⟩ := h.2
      refine ⟨j.succ, ?_, ?_⟩
      · simpa only [finCons_succ] using hj
      · intro y hy
        rcases Fin.eq_zero_or_eq_succ y with rfl | ⟨k, rfl⟩
        · simpa only [finCons_zero] using h.1
        · simpa only [finCons_succ] using hk k (fun h => hy (congrArg Fin.succ h))

theorem adjacent_ne_of_nodup {A : Type u} (l : List A) (h : l.Nodup) :
    Adjacent Ne l := by
  induction l with
  | nil => trivial
  | cons a l ih =>
      rw [List.nodup_cons] at h
      cases l with
      | nil => trivial
      | cons b t => exact ⟨fun he => h.1 (he ▸ List.mem_cons_self), ih h.2⟩

/-- Mixed-radix reflected Gray code, for arbitrary finite dependent alphabets,
    with an arbitrary prescribed starting vector. -/
theorem finite_product_gray (n : Nat) (C : Fin n → Type u)
    (start : (i : Fin n) → C i)
    (finite : ∀ i, ∃ l, CompleteFrom (start i) l) :
    ∃ l, CompleteFrom start l ∧ Adjacent CoordMove l := by
  induction n with
  | zero =>
      refine ⟨[start], ⟨by simp, ?_, rfl⟩, by trivial⟩
      intro x
      have hx : x = start := funext (fun i => Fin.elim0 i)
      simp [hx]
  | succ n ih =>
      obtain ⟨a, ha⟩ := finite 0
      obtain ⟨c, hc, hadj⟩ := ih (fun i => C i.succ) (fun i => start i.succ)
        (fun i => finite i.succ)
      refine ⟨(snake a c).map finCons, ?_, ?_⟩
      · refine ⟨?_, ?_, ?_⟩
        · rw [List.Nodup, List.pairwise_map]
          exact (nodup_snake a c ha.1 hc.1).imp fun h he => h (finCons_inj he)
        · intro x
          apply List.mem_map.mpr
          exact ⟨(x 0, fun i => x i.succ), (mem_snake _ _ _).2 ⟨ha.2.1 _, hc.2.1 _⟩,
            finCons_eta x⟩
        · cases a with
          | nil => cases ha.2.2
          | cons a as =>
            cases c with
            | nil => cases hc.2.2
            | cons c cs =>
              have ea : a = start 0 := Option.some.inj ha.2.2
              have ec : c = (fun i : Fin n => start i.succ) := Option.some.inj hc.2.2
              rw [List.head?_map, snake_head]
              change some (finCons (a, c)) = some start
              rw [ea, ec, finCons_eta]
      · exact adjacent_map finCons coordMove_finCons _ (adjacent_snake coordMove_symm a c
          (adjacent_ne_of_nodup a ha.1) hadj)

end FinProducts

section Ladder

variable {A : Type u}

/-- Traverse each rung before moving on. The track flips once per row. -/
def rungZig (b : Bool) : List A → List (Bool × A)
  | [] => []
  | a :: l => (b, a) :: (!b, a) :: rungZig (!b) l

@[simp] theorem rungZig_head (b : Bool) (a : A) (l : List A) :
    (rungZig b (a :: l)).head? = some (b, a) := rfl

theorem mem_rungZig (b : Bool) (p : Bool × A) (l : List A) :
    p ∈ rungZig b l ↔ p.2 ∈ l := by
  induction l generalizing b with
  | nil => simp [rungZig]
  | cons a l ih =>
      rcases p with ⟨q, x⟩
      cases b <;> cases q <;> simp [rungZig, ih, eq_comm, or_assoc]

theorem nodup_rungZig (b : Bool) (l : List A) (h : l.Nodup) :
    (rungZig b l).Nodup := by
  induction l generalizing b with
  | nil => simp [rungZig]
  | cons a l ih =>
      rw [List.nodup_cons] at h
      change ((b, a) :: (!b, a) :: rungZig (!b) l).Nodup
      simp only [List.nodup_cons, List.mem_cons, mem_rungZig]
      refine ⟨?_, h.1, ih (!b) h.2⟩
      intro he
      rcases he with he | hm
      · have hb : b = !b := congrArg Prod.fst he
        cases b <;> contradiction
      · exact h.1 hm

theorem adjacent_rungZig (R : A → A → Prop) (b : Bool) (l : List A)
    (h : Adjacent R l) : Adjacent (ProductMove Ne R) (rungZig b l) := by
  induction l generalizing b with
  | nil => trivial
  | cons a l ih =>
      have hr : ProductMove Ne R (b, a) (!b, a) :=
        Or.inl ⟨by change b ≠ !b; cases b <;> decide, rfl⟩
      cases l with
      | nil => exact ⟨hr, trivial⟩
      | cons c l =>
          have hs : ProductMove Ne R (!b, a) (!b, c) := Or.inr ⟨rfl, h.1⟩
          exact ⟨hr, hs, ih (!b) h.2⟩

def flipCount (b : Bool) : Nat → Bool
  | 0 => b
  | k+1 => flipCount (!b) k

theorem rungZig_last (b : Bool) (l : List A) :
    (rungZig b l).getLast? = l.getLast?.map (fun a => (flipCount b l.length, a)) := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih =>
      cases l with
      | nil => rfl
      | cons c l =>
          change ((b, a) :: (!b, a) :: rungZig (!b) (c :: l)).getLast? =
            (a :: c :: l).getLast?.map (fun x => (flipCount b (a :: c :: l).length, x))
          rw [List.getLast?_cons_cons]
          have hr : ((!b, a) :: rungZig (!b) (c :: l)).getLast? =
              (rungZig (!b) (c :: l)).getLast? := by
            exact List.getLast?_cons_cons
          rw [hr, ih, List.getLast?_cons_cons]
          rfl

end Ladder


section RootRung

variable [DecidableEq V]

@[simp] theorem replace_at (a : ParentMap G r) (x : {x : V // x ≠ r})
    (e : {e : E // G.head e = x.val}) : replace G r a x e x = e := by
  simp [replace]

@[simp] theorem replace_away (a : ParentMap G r) (x : {x : V // x ≠ r})
    (e : {e : E // G.head e = x.val}) (z : {x : V // x ≠ r}) (h : z ≠ x) :
    replace G r a x e z = a z := by
  simp [replace, h]

/-- A root arc can be installed at its head in any arborescence. -/
theorem valid_replace_root (a : ParentMap G r) (x : {x : V // x ≠ r})
    (e : {e : E // G.head e = x.val}) (he : G.tail e.val = r)
    (ha : Valid G r a) : Valid G r (replace G r a x e) := by
  apply valid_replace_of_avoid G r a x e ha
  rw [he]
  exact .root

/-- On a fixed-row fiber, overwriting the fixed arc does not identify different rows. -/
theorem replace_injective_on_row (a b : ParentMap G r) (x : {x : V // x ≠ r})
    (e : {e : E // G.head e = x.val}) (hrow : a x = b x)
    (h : replace G r a x e = replace G r b x e) : a = b := by
  funext y
  by_cases hy : y = x
  · subst y
    exact hrow
  · simpa only [replace_away G r a x e y hy, replace_away G r b x e y hy]
      using congrFun h y

/-- Horizontal same-head moves remain valid on both tracks of the row fiber. -/
theorem exchange_replace_same_row (a b : ParentMap G r) (x : {x : V // x ≠ r})
    (e : {e : E // G.head e = x.val}) (hrow : a x = b x)
    (hab : Exchange G r a b) :
    Exchange G r (replace G r a x e) (replace G r b x e) := by
  obtain ⟨y, hy, hz⟩ := hab
  have hyx : y ≠ x := by
    intro h
    subst y
    exact hy (congrArg Subtype.val hrow)
  refine ⟨y, ?_, ?_⟩
  · simpa only [replace_away G r a x e y hyx, replace_away G r b x e y hyx] using hy
  · intro z hzy
    by_cases hzx : z = x
    · subst z
      simp
    · simpa only [replace_away G r a x e z hzx, replace_away G r b x e z hzx]
        using hz z hzy

/-- The intrinsic row graph has an exact ladder embedding via its fixed arc f
    and a competing root arc e at the same head. -/
abbrev RootRow (x : {x : V // x ≠ r}) (f : {e : E // G.head e = x.val}) :=
  {a : ParentMap G r // Valid G r a ∧ a x = f}

def rowLift (x : {x : V // x ≠ r}) (f e : {e : E // G.head e = x.val})
    (p : Bool × RootRow G r x f) : ParentMap G r :=
  if p.1 then replace G r p.2.val x e else p.2.val

theorem rowLift_valid (x : {x : V // x ≠ r}) (f e : {e : E // G.head e = x.val})
    (he : G.tail e.val = r) (p : Bool × RootRow G r x f) :
    Valid G r (rowLift G r x f e p) := by
  rcases p with ⟨b, a⟩
  cases b
  · exact a.property.1
  · exact valid_replace_root G r a.val x e he a.property.1

theorem rowLift_injective (x : {x : V // x ≠ r}) (f e : {e : E // G.head e = x.val})
    (hf : f ≠ e) {p q : Bool × RootRow G r x f}
    (h : rowLift G r x f e p = rowLift G r x f e q) : p = q := by
  rcases p with ⟨b, a⟩
  rcases q with ⟨c, d⟩
  rcases b <;> rcases c
  · exact congrArg (fun x => (false, x)) (Subtype.ext h)
  · have hh := congrFun h x
    change a.val x = replace G r d.val x e x at hh
    rw [a.property.2, replace_at] at hh
    exact (hf hh).elim
  · have hh := congrFun h x
    change replace G r a.val x e x = d.val x at hh
    rw [d.property.2, replace_at] at hh
    exact (hf hh.symm).elim
  · apply congrArg (fun x => (true, x))
    apply Subtype.ext
    exact replace_injective_on_row G r a.val d.val x e (a.property.2.trans d.property.2.symm) h

theorem rowLift_exchange (x : {x : V // x ≠ r}) (f e : {e : E // G.head e = x.val})
    (hf : f ≠ e) (p q : Bool × RootRow G r x f)
    (hpq : ProductMove Ne (fun a b => Exchange G r a.val b.val) p q) :
    Exchange G r (rowLift G r x f e p) (rowLift G r x f e q) := by
  rcases p with ⟨b, a⟩
  rcases q with ⟨c, d⟩
  cases hpq with
  | inl hh =>
      rcases hh with ⟨hbc, had⟩
      change a = d at had
      subst d
      have hchange : (a.val x).val ≠ e.val := by
        rw [a.property.2]
        exact fun h => hf (Subtype.ext h)
      cases b <;> cases c
      · exact (hbc rfl).elim
      · exact exchange_replace G r a.val x e hchange
      · exact exchange_symm G r (exchange_replace G r a.val x e hchange)
      · exact (hbc rfl).elim
  | inr hh =>
      rcases hh with ⟨hbc, had⟩
      change b = c at hbc
      subst c
      cases b
      · exact had
      · exact exchange_replace_same_row G r a.val d.val x e
          (a.property.2.trans d.property.2.symm) had

end RootRung


section Segments

variable {A : Type u}

/-- Free-splice graph. Off-row states have only track false. A connector
    between a row and a single state admits both tracks. -/
def SegmentMove (isRow : A → Bool) (R : A → A → Prop) (p q : Bool × A) : Prop :=
  (p.2 = q.2 ∧ isRow p.2 = true ∧ p.1 ≠ q.1) ∨
  (R p.2 q.2 ∧ (isRow p.2 = true → isRow q.2 = true → p.1 = q.1))

def segmentLift (isRow : A → Bool) (b : Bool) : List A → List (Bool × A)
  | [] => []
  | a :: l =>
      if isRow a then (b, a) :: (!b, a) :: segmentLift isRow (!b) l
      else (false, a) :: segmentLift isRow b l

theorem segmentLift_head (isRow : A → Bool) (b : Bool) (a : A) (l : List A) :
    (segmentLift isRow b (a :: l)).head? = some ((if isRow a then b else false), a) := by
  simp only [segmentLift]
  split <;> rfl

theorem mem_segmentLift (isRow : A → Bool) (b : Bool) (p : Bool × A) (l : List A) :
    p ∈ segmentLift isRow b l ↔ p.2 ∈ l ∧ (p.1 = true → isRow p.2 = true) := by
  induction l generalizing b with
  | nil => simp [segmentLift]
  | cons a l ih =>
      rcases p with ⟨q, x⟩
      cases hr : isRow a <;> cases b <;> cases q <;>
        simp [segmentLift, ih, hr, or_assoc]
      all_goals by_cases e : x = a <;> simp_all

theorem nodup_segmentLift (isRow : A → Bool) (b : Bool) (l : List A) (h : l.Nodup) :
    (segmentLift isRow b l).Nodup := by
  induction l generalizing b with
  | nil => simp [segmentLift]
  | cons a l ih =>
      rw [List.nodup_cons] at h
      by_cases hr : isRow a = true
      · simp only [segmentLift, hr, if_true, List.nodup_cons, List.mem_cons, mem_segmentLift]
        refine ⟨?_, fun hh => h.1 hh.1, ih (!b) h.2⟩
        intro he
        rcases he with he | hm
        · have hb : b = !b := congrArg Prod.fst he
          cases b <;> contradiction
        · exact h.1 hm.1
      · rw [segmentLift, if_neg hr, List.nodup_cons, mem_segmentLift]
        exact ⟨fun hm => h.1 hm.1, ih b h.2⟩

theorem adjacent_segmentLift (isRow : A → Bool) (R : A → A → Prop)
    (b : Bool) (l : List A) (h : Adjacent R l) :
    Adjacent (SegmentMove isRow R) (segmentLift isRow b l) := by
  induction l generalizing b with
  | nil => trivial
  | cons a l ih =>
      by_cases hr : isRow a = true
      · have rung : SegmentMove isRow R (b, a) (!b, a) :=
          Or.inl ⟨rfl, hr, by change b ≠ !b; cases b <;> decide⟩
        simp only [segmentLift, hr, if_true]
        cases l with
        | nil => exact ⟨rung, trivial⟩
        | cons c t =>
            by_cases hc : isRow c = true
            · simp only [segmentLift, hc, if_true]
              exact ⟨rung, Or.inr ⟨h.1, fun _ _ => rfl⟩, by
                simpa only [segmentLift, hc, if_true] using ih (!b) h.2⟩
            · simp only [segmentLift, hc, if_false]
              exact ⟨rung, Or.inr ⟨h.1, fun _ h => (hc h).elim⟩, by
                simpa only [segmentLift, hc, if_false] using ih (!b) h.2⟩
      · simp only [segmentLift, hr, if_false]
        cases l with
        | nil => trivial
        | cons c t =>
            by_cases hc : isRow c = true
            · simp only [segmentLift, hc, if_true]
              exact ⟨Or.inr ⟨h.1, fun h _ => (hr h).elim⟩, by
                simpa only [segmentLift, hc, if_true] using ih b h.2⟩
            · simp only [segmentLift, hc, if_false]
              exact ⟨Or.inr ⟨h.1, fun h _ => (hr h).elim⟩, by
                simpa only [segmentLift, hc, if_false] using ih b h.2⟩

end Segments


section NoAux

variable [DecidableEq V] [DecidableEq E]

def origTrack (x : {x : V // x ≠ r}) (e : {e : E // G.head e = x.val})
    (p : Bool × ParentMap G r) : ParentMap G r :=
  if p.1 then replace G r p.2 x e else p.2

omit [DecidableEq E] in
theorem replace_restore (a : ParentMap G r) (x : {x : V // x ≠ r})
    (e : {e : E // G.head e = x.val}) :
    replace G r (replace G r a x e) x (a x) = a := by
  funext y
  by_cases hy : y = x
  · subst y
    exact replace_at G r _ _ _
  · exact (replace_away G r (replace G r a x e) x (a x) y hy).trans
      (replace_away G r a x e y hy)

omit [DecidableEq E] in
theorem exchange_at_of_diff (a b : ParentMap G r) (x : {x : V // x ≠ r})
    (hab : Exchange G r a b) (h : a x ≠ b x) :
    ∀ y, y ≠ x → (a y).val = (b y).val := by
  obtain ⟨z, _, hz⟩ := hab
  by_cases hxz : x = z
  · subst z
    exact hz
  · exact (h (Subtype.ext (hz x hxz))).elim

theorem adjacent_map_mem {A : Type u} {B : Type v} {R : A → A → Prop} {S : B → B → Prop}
    (f : A → B) (l : List A) (hl : Adjacent R l)
    (h : ∀ a ∈ l, ∀ b ∈ l, R a b → S (f a) (f b)) : Adjacent S (l.map f) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
      cases l with
      | nil => trivial
      | cons b t =>
          exact ⟨h a (List.mem_cons_self) b
            (List.mem_cons_of_mem a List.mem_cons_self) hl.1,
            ih hl.2 (fun a ha b hb hr => h a (List.mem_cons_of_mem _ ha)
              b (List.mem_cons_of_mem _ hb) hr)⟩

def rowFlag (x : {x : V // x ≠ r}) (f : {e : E // G.head e = x.val})
    (a : ParentMap G r) : Bool := decide (a x = f)

omit [DecidableEq V] in
theorem rowFlag_iff (x : {x : V // x ≠ r}) (f : {e : E // G.head e = x.val})
    (a : ParentMap G r) : rowFlag G r x f a = true ↔ a x = f := by
  simp [rowFlag]

theorem origTrack_inj_on_segment (x : {x : V // x ≠ r})
    (f e : {e : E // G.head e = x.val}) (l : List (ParentMap G r))
    (old : ∀ a ∈ l, a x ≠ e) {p q : Bool × ParentMap G r}
    (hp : p ∈ segmentLift (rowFlag G r x f) false l)
    (hq : q ∈ segmentLift (rowFlag G r x f) false l)
    (h : origTrack G r x e p = origTrack G r x e q) : p = q := by
  have hp := (mem_segmentLift (rowFlag G r x f) false p l).mp hp
  have hq := (mem_segmentLift (rowFlag G r x f) false q l).mp hq
  rcases p with ⟨b, a⟩
  rcases q with ⟨c, d⟩
  cases b <;> cases c
  · exact congrArg (fun a => (false, a)) h
  · have hh := congrFun h x
    change a x = replace G r d x e x at hh
    rw [replace_at] at hh
    exact (old a hp.1 hh).elim
  · have hh := congrFun h x
    change replace G r a x e x = d x at hh
    rw [replace_at] at hh
    exact (old d hq.1 hh.symm).elim
  · have ha := (rowFlag_iff G r x f a).mp (hp.2 rfl)
    have hd := (rowFlag_iff G r x f d).mp (hq.2 rfl)
    exact congrArg (fun a => (true, a))
      (replace_injective_on_row G r a d x e (ha.trans hd.symm) h)

theorem origTrack_move (x : {x : V // x ≠ r})
    (f e : {e : E // G.head e = x.val}) (p q : Bool × ParentMap G r)
    (hp : p.1 = true → rowFlag G r x f p.2 = true)
    (hq : q.1 = true → rowFlag G r x f q.2 = true)
    (ap : p.2 x ≠ e) (aq : q.2 x ≠ e)
    (h : SegmentMove (rowFlag G r x f) (Exchange G r) p q) :
    Exchange G r (origTrack G r x e p) (origTrack G r x e q) := by
  rcases p with ⟨b, a⟩
  rcases q with ⟨c, d⟩
  cases h with
  | inl hr =>
      rcases hr with ⟨he, _, hbc⟩
      change a = d at he
      subst d
      have hh : (a x).val ≠ e.val := fun h => ap (Subtype.ext h)
      cases b <;> cases c
      · exact (hbc rfl).elim
      · exact exchange_replace G r a x e hh
      · exact exchange_symm G r (exchange_replace G r a x e hh)
      · exact (hbc rfl).elim
  | inr he =>
      rcases he with ⟨hab, cond⟩
      cases b <;> cases c
      · exact hab
      · have hd := (rowFlag_iff G r x f d).mp (hq rfl)
        have hne : a x ≠ d x := by
          intro he
          have he' : a x = f := he.trans hd
          exact Bool.noConfusion (cond ((rowFlag_iff G r x f a).mpr he') (hq rfl))
        refine ⟨x, ?_, ?_⟩
        · exact fun hh => ap (Subtype.ext (hh.trans (congrArg Subtype.val
              (replace_at G r d x e))))
        · intro y hy
          change (a y).val = (replace G r d x e y).val
          rw [replace_away G r d x e y hy]
          exact exchange_at_of_diff G r a d x hab hne y hy
      · have ha := (rowFlag_iff G r x f a).mp (hp rfl)
        have hne : a x ≠ d x := by
          intro he
          have he' : d x = f := he.symm.trans ha
          exact Bool.noConfusion (cond (hp rfl) ((rowFlag_iff G r x f d).mpr he'))
        refine ⟨x, ?_, ?_⟩
        · exact fun hh => aq (Subtype.ext (hh.symm.trans (congrArg Subtype.val
              (replace_at G r a x e))))
        · intro y hy
          change (replace G r a x e y).val = (d y).val
          rw [replace_away G r a x e y hy]
          exact exchange_at_of_diff G r a d x hab hne y hy
      · exact exchange_replace_same_row G r a d x e
          (((rowFlag_iff G r x f a).mp (hp rfl)).trans
           ((rowFlag_iff G r x f d).mp (hq rfl)).symm) hab

end NoAux


/-- An exact Hamilton listing, with the prescribed start path. -/
def ListsAll [DecidableEq V] (path : List E) (l : List (ParentMap G r)) : Prop :=
  l.Nodup ∧
  (∀ a, a ∈ l ↔ Valid G r a) ∧
  Adjacent (Exchange G r) l ∧
  ∃ a rest, l = a :: rest ∧ Extends G r a path

section DAG

theorem finRange_nodup (n : Nat) : (List.finRange n).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.finRange_succ, List.nodup_cons]
      constructor
      · intro h
        obtain ⟨i, _, hi⟩ := List.mem_map.mp h
        exact Fin.succ_ne_zero i hi
      · rw [List.Nodup, List.pairwise_map]
        exact ih.imp fun h he => h (Fin.succ_inj.mp he)

theorem mem_finRange {n : Nat} (x : Fin n) : x ∈ List.finRange n :=
  List.mem_ofFn.mpr ⟨x, rfl⟩

def select {A : Type u} (p : A → Prop) [DecidablePred p] (l : List A) : List {x // p x} :=
  l.filterMap (fun x => if h : p x then some ⟨x, h⟩ else none)

theorem mem_select {A : Type u} (p : A → Prop) [DecidablePred p] (l : List A)
    (x : {x // p x}) : x ∈ select p l ↔ x.val ∈ l := by
  unfold select
  rw [List.mem_filterMap]
  constructor
  · intro h
    obtain ⟨y, hy, hyx⟩ := h
    split at hyx
    · have h : y = x.val := congrArg Subtype.val (Option.some.inj hyx)
      rwa [h] at hy
    · contradiction
  · intro h
    exact ⟨x.val, h, by simp [x.property]⟩

theorem nodup_select {A : Type u} (p : A → Prop) [DecidablePred p] (l : List A)
    (h : l.Nodup) : (select p l).Nodup := by
  induction l with
  | nil => simp [select]
  | cons x l ih =>
      rw [List.nodup_cons] at h
      unfold select
      rw [List.filterMap_cons]
      by_cases hx : p x
      · rw [dif_pos hx, List.nodup_cons]
        exact ⟨fun he => h.1 ((mem_select p l ⟨x, hx⟩).mp he), ih h.2⟩
      · simpa only [dif_neg hx] using ih h.2

theorem subtype_complete {n : Nat} (p : Fin n → Prop) [DecidablePred p]
    (start : {x // p x}) : ∃ l, CompleteFrom start l := by
  let all := select p (List.finRange n)
  have hd : all.Nodup := nodup_select p _ (finRange_nodup n)
  have hm : ∀ x : {x // p x}, x ∈ all := fun x => (mem_select p _ x).2 (mem_finRange x.val)
  refine ⟨start :: all.erase start, ⟨List.nodup_cons.mpr ⟨hd.not_mem_erase, hd.erase _⟩, ?_, rfl⟩⟩
  intro x
  by_cases hx : x = start
  · exact List.mem_cons.mpr (Or.inl hx)
  · exact List.mem_cons.mpr (Or.inr (hd.mem_erase_iff.mpr ⟨hx, hm x⟩))

def rootSwap {n : Nat} (r x : Fin (n + 1)) : Fin (n + 1) :=
  if x = r then 0 else if x = 0 then r else x

theorem rootSwap_involutive {n : Nat} (r x : Fin (n + 1)) :
    rootSwap r (rootSwap r x) = x := by
  by_cases hr : r = 0
  · subst r
    by_cases hx : x = (0 : Fin (n + 1))
    · simp [rootSwap, hx]
    · simp [rootSwap, hx]
  · by_cases hx : x = r
    · subst x
      simp [rootSwap, Ne.symm hr]
    · by_cases hz : x = 0
      · subst x
        simp [rootSwap, Ne.symm hr]
      · simp [rootSwap, hx, hz]

theorem rootSwap_zero {n : Nat} (r : Fin (n + 1)) : rootSwap r 0 = r := by
  by_cases h : r = 0
  · simp [rootSwap, h]
  · simp [rootSwap, Ne.symm h]

theorem rootSwap_root {n : Nat} (r : Fin (n + 1)) : rootSwap r r = 0 := by
  simp [rootSwap]

def nonroot {n : Nat} (r : Fin (n + 1)) (i : Fin n) :
    {x : Fin (n + 1) // x ≠ r} :=
  ⟨rootSwap r i.succ, fun h =>
    Fin.succ_ne_zero i (by
      rw [← rootSwap_involutive r i.succ, h, rootSwap_root])⟩

def nonrootIndex {n : Nat} (r : Fin (n + 1)) (x : {x : Fin (n + 1) // x ≠ r}) : Fin n :=
  (rootSwap r x.val).pred (fun h => x.property (by
    rw [← rootSwap_involutive r x.val, h, rootSwap_zero]))

theorem index_nonroot {n : Nat} (r : Fin (n + 1)) (i : Fin n) :
    nonrootIndex r (nonroot r i) = i := by
  apply Fin.succ_inj.mp
  simp only [nonrootIndex, Fin.succ_pred, nonroot, rootSwap_involutive]

theorem nonroot_index {n : Nat} (r : Fin (n + 1)) (x : {x : Fin (n + 1) // x ≠ r}) :
    nonroot r (nonrootIndex r x) = x := by
  apply Subtype.ext
  simp only [nonroot, nonrootIndex, Fin.succ_pred, rootSwap_involutive]

variable {n m : Nat} (D : Digraph (Fin (n + 1)) (Fin m)) (root : Fin (n + 1))
abbrev Incoming (i : Fin n) := {e : Fin m // D.head e = (nonroot root i).val}

def toParent (a : (i : Fin n) → Incoming D root i) : ParentMap D root :=
  fun x => ⟨(a (nonrootIndex root x)).val,
    (a (nonrootIndex root x)).property.trans (congrArg Subtype.val (nonroot_index root x))⟩

theorem toParent_apply_val (a : (i : Fin n) → Incoming D root i)
    (x : {x : Fin (n + 1) // x ≠ root}) :
    (toParent D root a x).val = (a (nonrootIndex root x)).val := rfl

theorem toParent_nonroot_val (a : (i : Fin n) → Incoming D root i) (i : Fin n) :
    (toParent D root a (nonroot root i)).val = (a i).val :=
  (toParent_apply_val D root a _).trans
    (congrArg (fun j => (a j).val) (index_nonroot root i))

theorem toParent_inj {a b : (i : Fin n) → Incoming D root i}
    (h : toParent D root a = toParent D root b) : a = b := by
  funext i
  apply Subtype.ext
  have hx := congrArg (fun p : ParentMap D root => (p (nonroot root i)).val) h
  simpa only [toParent_nonroot_val] using hx

theorem toParent_ofParent (a : ParentMap D root) :
    toParent D root (fun i => a (nonroot root i)) = a := by
  funext x
  apply Subtype.ext
  exact congrArg (fun y => (a y).val) (nonroot_index root x)

theorem toParent_move (a b : (i : Fin n) → Incoming D root i)
    (h : CoordMove a b) : Exchange D root (toParent D root a) (toParent D root b) := by
  obtain ⟨i, hi, hj⟩ := h
  refine ⟨nonroot root i, ?_, ?_⟩
  · simp only [toParent_nonroot_val]
    exact fun he => hi (Subtype.ext he)
  · intro x hx
    simp only [toParent_apply_val]
    apply congrArg Subtype.val (hj _ ?_)
    intro he
    apply hx
    rw [← nonroot_index root x, he]

/-- The complete DAG listing theorem, starting at any selected arborescence.
    A strict rank certificate is the input form of acyclicity. -/
theorem dag_lists_all_from (d : Fin (n + 1) → Nat)
    (ranked : ∀ e, d (D.tail e) < d (D.head e))
    (a : ParentMap D root) (path : List (Fin m)) (pathIn : Extends D root a path) :
    ∃ l, ListsAll D root path l := by
  let pref : (i : Fin n) → Incoming D root i := fun i => a (nonroot root i)
  obtain ⟨as, ha, hadd⟩ := finite_product_gray n (Incoming D root) pref
    (fun i => subtype_complete (fun e => D.head e = (nonroot root i).val) (pref i))
  refine ⟨as.map (toParent D root), ?_, ?_, ?_, ?_⟩
  · rw [List.Nodup, List.pairwise_map]
    exact ha.1.imp fun h he => h (toParent_inj D root he)
  · intro p
    refine ⟨fun _ => valid_of_rank D root p d ranked, fun _ => ?_⟩
    exact List.mem_map.mpr ⟨fun i => p (nonroot root i), ha.2.1 _,
      toParent_ofParent D root p⟩
  · exact adjacent_map (toParent D root) (toParent_move D root) as hadd
  · cases as with
    | nil => cases ha.2.2
    | cons x xs =>
        have eq : x = pref := Option.some.inj ha.2.2
        subst x
        refine ⟨toParent D root pref, xs.map (toParent D root), rfl, ?_⟩
        have h : toParent D root pref = a := toParent_ofParent D root a
        rwa [h]

end DAG


section NoAuxListing

variable [DecidableEq V] [DecidableEq E]

theorem nodup_map_mem {A : Type u} {B : Type v} (l : List A) (f : A → B)
    (hd : l.Nodup) (hf : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
      rw [List.map_cons, List.nodup_cons]
      rw [List.nodup_cons] at hd
      constructor
      · intro hm
        obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
        have eq := hf b (List.mem_cons_of_mem a hb) a List.mem_cons_self he
        exact hd.1 (eq ▸ hb)
      · exact ih hd.2 (fun b hb c hc he =>
          hf b (List.mem_cons_of_mem a hb) c (List.mem_cons_of_mem a hc) he)

/-- The genuinely cyclic free-endpoint step: when there are no auxiliary trees,
    a listing in the deleted-arc fiber lifts to a full listing, preserving any
    prescribed initial tree and its path. The auxiliary-empty condition is
    made explicit as feasibility of replacing e by f. -/
theorem noAux_lists_all
    (x : {x : V // x ≠ r}) (f e : {e : E // G.head e = x.val})
    (hfe : f ≠ e) (he : G.tail e.val = r) (path : List E)
    (a : ParentMap G r) (rest : List (ParentMap G r))
    (first : Extends G r a path)
    (uq : (a :: rest).Nodup)
    (covers : ∀ q, q ∈ a :: rest ↔ Valid G r q ∧ q x ≠ e)
    (steps : Adjacent (Exchange G r) (a :: rest))
    (noAux : ∀ q : ParentMap G r, Valid G r q → q x = e →
      Valid G r (replace G r q x f)) :
    ∃ l, ListsAll G r path l := by
  let p := segmentLift (rowFlag G r x f) false (a :: rest)
  let lift := origTrack G r x e
  have old : ∀ q ∈ a :: rest, q x ≠ e := fun q hq => ((covers q).mp hq).2
  refine ⟨p.map lift, ?_, ?_, ?_, ?_⟩
  · exact nodup_map_mem p lift (nodup_segmentLift _ _ _ uq)
        (fun _ hq _ hr hh => origTrack_inj_on_segment G r x f e (a :: rest) old hq hr hh)
  · intro q
    constructor
    · intro hq
      obtain ⟨⟨b, t⟩, ht, rfl⟩ := List.mem_map.mp hq
      have hold := ((mem_segmentLift _ _ _ _).mp ht).1
      cases b
      · exact ((covers t).mp hold).1
      · exact valid_replace_root G r t x e he (((covers t).mp hold).1)
    · intro valid
      by_cases hex : q x = e
      · let z := replace G r q x f
        have hx : z x = f := replace_at G r q x f
        have hz : z ∈ a :: rest := (covers z).mpr
          ⟨noAux q valid hex, fun h => hfe (hx.symm.trans h)⟩
        have hm : (true, z) ∈ p := (mem_segmentLift _ _ _ _).mpr
          ⟨hz, fun _ => (rowFlag_iff G r x f z).mpr hx⟩
        apply List.mem_map.mpr
        refine ⟨(true, z), hm, ?_⟩
        change replace G r (replace G r q x f) x e = q
        rw [← hex]
        exact replace_restore G r q x f
      · have hq : q ∈ a :: rest := (covers q).mpr ⟨valid, hex⟩
        exact List.mem_map.mpr
          ⟨(false, q), (mem_segmentLift _ _ _ _).mpr ⟨hq, by simp⟩, rfl⟩
  · refine adjacent_map_mem lift p (adjacent_segmentLift _ _ _ _ steps) ?_
    intro b hb c hc hh
    have hb := (mem_segmentLift _ _ _ _).mp hb
    have hc := (mem_segmentLift _ _ _ _).mp hc
    exact origTrack_move G r x f e b c hb.2 hc.2 (old b.2 hb.1) (old c.2 hc.1) hh
  · have hp : (p.map lift).head? = some a := by
      rw [List.head?_map]
      change Option.map lift (segmentLift (rowFlag G r x f) false (a :: rest)).head? =
        some a
      rw [segmentLift_head]
      cases h : rowFlag G r x f a <;> simp [h, lift, origTrack]
    cases eq : p.map lift with
    | nil => rw [eq] at hp; contradiction
    | cons y ys =>
        rw [eq] at hp
        change some y = some a at hp
        have hya := Option.some.inj hp
        subst y
        exact ⟨a, ys, rfl, first⟩

/-- Adding a labelled parallel root arc gives the unconditional no-aux step. -/
theorem parallel_root_lists_all
    (x : {x : V // x ≠ r}) (f e : {e : E // G.head e = x.val})
    (hfe : f ≠ e) (hf : G.tail f.val = r) (he : G.tail e.val = r) (path : List E)
    (a : ParentMap G r) (rest : List (ParentMap G r))
    (first : Extends G r a path) (uq : (a :: rest).Nodup)
    (covers : ∀ q, q ∈ a :: rest ↔ Valid G r q ∧ q x ≠ e)
    (steps : Adjacent (Exchange G r) (a :: rest)) :
    ∃ l, ListsAll G r path l :=
  noAux_lists_all G r x f e hfe he path a rest first uq covers steps
    (fun q hq _ => valid_replace_root G r q x f hf hq)

end NoAuxListing


section ReRoot

variable {A : Type u}

/-- Following an arbitrary parent function upwards to target without taking a
    step out of blocked. A route can finish at the blocked vertex. -/
inductive UpPath (p : A → A) (blocked target : A) : A → Nat → Prop where
  | stop : UpPath p blocked target target 0
  | step (x : A) {k : Nat} :
      x ≠ blocked → UpPath p blocked target (p x) k →
      UpPath p blocked target x (k + 1)

theorem upPath_view (p : A → A) (blocked target x : A) (k : Nat)
    (h : UpPath p blocked target x k) :
    (x = target ∧ k = 0) ∨
      ∃ j, x ≠ blocked ∧ k = j + 1 ∧ UpPath p blocked target (p x) j := by
  cases h with
  | stop => exact Or.inl ⟨rfl, rfl⟩
  | @step y j hy hh => exact Or.inr ⟨j, hy, rfl, hh⟩

theorem rootDepth_unique (p : A → A) (r : A) {x : A} {j k : Nat}
    (hj : UpPath p r r x j) (hk : UpPath p r r x k) : j = k := by
  induction hj generalizing k with
  | stop =>
      rcases upPath_view p r r r k hk with h | ⟨_, h, _, _⟩
      · exact h.2.symm
      · exact (h rfl).elim
  | @step y j hy hj ih =>
      rcases upPath_view p r r y k hk with h | ⟨n, _, hn, hz⟩
      · exact (hy h.1).elim
      · rw [hn, ih hz]

variable [DecidableEq A]

/-- Functional presentation of the auxiliary bridge: v becomes the root,
    and the old root r acquires parent z. -/
def rerootBridge (p : A → A) (r v z : A) (x : A) : A :=
  if x = v then v else if x = r then z else p x

theorem bridge_v_route (p : A → A) (r v z : A) {x : A} {k : Nat}
    (h : UpPath p r v x k) : ∃ j, UpPath (rerootBridge p r v z) v v x j := by
  induction h with
  | stop => exact ⟨0, .stop⟩
  | @step y j hy h ih =>
      by_cases hv : y = v
      · subst y
        exact ⟨0, .stop⟩
      · obtain ⟨n, hn⟩ := ih
        exact ⟨n + 1, .step y hv (by simpa [rerootBridge, hv, hy] using hn)⟩

theorem bridge_valid_of_branch (p : A → A) (r v z : A) (rv : r ≠ v)
    (old : ∀ x, ∃ k, UpPath p r r x k)
    (branch : ∃ k, UpPath p r v z k) :
    ∀ x, ∃ j, UpPath (rerootBridge p r v z) v v x j := by
  obtain ⟨k, hk⟩ := branch
  obtain ⟨j, hj⟩ := bridge_v_route p r v z hk
  have hr : UpPath (rerootBridge p r v z) v v r (j + 1) :=
    .step r rv (by simpa [rerootBridge, rv] using hj)
  intro x
  obtain ⟨n, hn⟩ := old x
  induction hn with
  | stop => exact ⟨j + 1, hr⟩
  | @step y n hy hn ih =>
      by_cases hv : y = v
      · subst y
        exact ⟨0, .stop⟩
      · obtain ⟨d, hd⟩ := ih
        exact ⟨d + 1, .step y hv (by simpa [rerootBridge, hv, hy] using hd)⟩

theorem old_valid_of_bridge (p : A → A) (r v z : A) (rv : r ≠ v)
    (edge : p v = r) (aux : ∀ x, ∃ k, UpPath (rerootBridge p r v z) v v x k) :
    ∀ x, ∃ j, UpPath p r r x j := by
  have hv : UpPath p r r v 1 := .step v (Ne.symm rv) (edge.symm ▸ UpPath.stop)
  intro x
  obtain ⟨n, hn⟩ := aux x
  induction hn with
  | stop => exact ⟨1, hv⟩
  | @step y n hy hn ih =>
      by_cases h : y = r
      · subst y
        exact ⟨0, .stop⟩
      · obtain ⟨d, hd⟩ := ih
        exact ⟨d + 1, .step y h (by simpa [rerootBridge, hy, h] using hd)⟩

theorem branch_of_bridge_depth (p : A → A) (r v z : A) {x : A} {j k : Nat}
    (hx : UpPath (rerootBridge p r v z) v v x j)
    (hr : UpPath (rerootBridge p r v z) v v r k)
    (lt : j < k) : UpPath p r v x j := by
  induction hx with
  | stop => exact .stop
  | @step y j hy hx ih =>
      have hn : y ≠ r := by
        intro h
        subst y
        have eq := rootDepth_unique _ v (.step r hy hx) hr
        omega
      exact .step y hn (by
        simpa [rerootBridge, hn, hy] using ih (by omega))

/-- Exact functional rerooting equivalence for the nonempty auxiliary case.
    Arc identities and the forced bridge must still be transported separately. -/
theorem bridge_iff_old_valid_and_branch (p : A → A) (r v z : A)
    (rv : r ≠ v) (edge : p v = r) :
    (∀ x, ∃ k, UpPath (rerootBridge p r v z) v v x k) ↔
    (∀ x, ∃ k, UpPath p r r x k) ∧ (∃ k, UpPath p r v z k) := by
  constructor
  · intro aux
    obtain ⟨k, hk⟩ := aux z
    have hr : UpPath (rerootBridge p r v z) v v r (k + 1) :=
      .step r rv (by simpa [rerootBridge, rv] using hk)
    exact ⟨old_valid_of_bridge p r v z rv edge aux,
      ⟨k, branch_of_bridge_depth p r v z hk hr (Nat.lt_succ_self k)⟩⟩
  · intro h
    exact bridge_valid_of_branch p r v z rv h.1 h.2

end ReRoot


section ArcBridge

variable [DecidableEq V]

/-- Arcs of the auxiliary graph are labelled original arcs not entering r,
    plus one new labelled arc z → r. Arcs into v cannot be selected in a
    parent map rooted at v. -/
abbrev AuxArc := Sum {e : E // G.head e ≠ r} Unit

def auxGraph (z : V) : Digraph V (AuxArc G r) where
  tail := fun e => e.elim (fun e => G.tail e.val) (fun _ => z)
  head := fun e => e.elim (fun e => G.head e.val) (fun _ => r)

def toAux (v z : V) (a : ParentMap G r) : ParentMap (auxGraph G r z) v :=
  fun x =>
    if hx : x.val = r then ⟨.inr (), hx.symm⟩
    else
      let e := a ⟨x.val, hx⟩
      ⟨.inl ⟨e.val, fun he => hx (e.property.symm.trans he)⟩, e.property⟩

theorem aux_parent (v z : V) (a : ParentMap G r) (x : V) :
    parent (auxGraph G r z) v (toAux G r v z a) x =
      rerootBridge (parent G r a) r v z x := by
  by_cases hv : x = v
  · simp [parent, rerootBridge, hv]
  · by_cases hr : x = r
    · simp [parent, rerootBridge, toAux, auxGraph, hv, hr]
    · simp [parent, rerootBridge, toAux, auxGraph, hv, hr]

def readOriginal (v z : V) (b : ParentMap (auxGraph G r z) v)
    (x : V) (hv : x ≠ v) (hr : x ≠ r) : {e : E // G.head e = x} :=
  match h : (b ⟨x, hv⟩).val with
  | .inl e => ⟨e.val, by
      have eq := (b ⟨x, hv⟩).property
      rw [h] at eq
      exact eq⟩
  | .inr u => False.elim (hr (by
      have eq := (b ⟨x, hv⟩).property
      rw [h] at eq
      exact eq.symm))

omit [DecidableEq V] in
theorem readOriginal_of_inl (v z : V) (b : ParentMap (auxGraph G r z) v)
    (x : V) (hv : x ≠ v) (hr : x ≠ r) (e : {e : E // G.head e ≠ r})
    (h : (b ⟨x, hv⟩).val = .inl e) :
    (readOriginal G r v z b x hv hr).val = e.val := by
  unfold readOriginal
  split
  · rename_i a ha
    exact congrArg Subtype.val (Sum.inl.inj (ha.symm.trans h))
  · rename_i u hu
    exact (Sum.noConfusion (hu.symm.trans h))

def fromAux (x : {x : V // x ≠ r}) (e : {e : E // G.head e = x.val})
    (z : V) (b : ParentMap (auxGraph G r z) x.val) : ParentMap G r :=
  fun y =>
    if hy : y.val = x.val then
      ⟨e.val, e.property.trans hy.symm⟩
    else readOriginal G r x.val z b y.val hy y.property

theorem chosen_at_fromAux (x : {x : V // x ≠ r}) (e : {e : E // G.head e = x.val})
    (z : V) (b : ParentMap (auxGraph G r z) x.val) :
    fromAux G r x e z b x = e := by
  apply Subtype.ext
  simp [fromAux]

theorem from_to_aux (x : {x : V // x ≠ r}) (e : {e : E // G.head e = x.val})
    (z : V) (a : ParentMap G r) (he : a x = e) :
    fromAux G r x e z (toAux G r x.val z a) = a := by
  funext y
  by_cases hy : y = x
  · subst y
    exact (chosen_at_fromAux G r x e z _).trans he.symm
  · have h : y.val ≠ x.val := fun h => hy (Subtype.ext h)
    apply Subtype.ext
    change ((if hy : y.val = x.val then ⟨e.val, e.property.trans hy.symm⟩
        else readOriginal G r x.val z (toAux G r x.val z a) y.val hy y.property :
          {e : E // G.head e = y.val})).val = (a y).val
    rw [dif_neg h]
    let u : {e : E // G.head e ≠ r} :=
      ⟨(a y).val, fun eq => y.property ((a y).property.symm.trans eq)⟩
    exact readOriginal_of_inl G r x.val z _ y.val h y.property u (by
      simp [toAux, y.property, u])

theorem to_from_aux (x : {x : V // x ≠ r}) (e : {e : E // G.head e = x.val})
    (z : V) (b : ParentMap (auxGraph G r z) x.val) :
    toAux G r x.val z (fromAux G r x e z b) = b := by
  funext y
  apply Subtype.ext
  by_cases hr : y.val = r
  · simp only [toAux, hr, dif_pos]
    have hp := (b y).property
    cases eq : (b y).val with
    | inl u =>
        rw [eq] at hp
        exact (u.property (hp.trans hr)).elim
    | inr w => cases w; rfl
  · simp only [toAux, hr, dif_neg, fromAux, y.property]
    cases eq : (b y).val with
    | inl u =>
        have hu : (readOriginal G r x.val z b y.val y.property hr).val = u.val :=
          readOriginal_of_inl G r x.val z b y.val y.property hr u eq
        simp only [dif_neg (show ¬ False from not_false)]
        exact congrArg Sum.inl (Subtype.ext hu)
    | inr w =>
        have hp := (b y).property
        rw [eq] at hp
        exact (hr hp.symm).elim

theorem depth_iff_upPath (a : ParentMap G r) (z : V) (n : Nat) :
    Depth G r a z n ↔ UpPath (parent G r a) r r z n := by
  constructor
  · intro h
    induction h with
    | root => exact .stop
    | step y _ ih =>
        exact .step y.val y.property (by rw [parent_eq_tail G r a y]; exact ih)
  · intro h
    induction h with
    | stop => exact .root
    | step y h _ ih =>
        exact .step ⟨y, h⟩ (by
          simpa only [parent_eq_tail G r a ⟨y, h⟩] using ih)

omit [DecidableEq V] in
theorem reach_of_depth (a : ParentMap G r) {x : V} {n : Nat}
    (h : Depth G r a x n) : Reach G r a x := by
  induction h with
  | root => exact .root
  | step y _ ih => exact .step y ih

theorem valid_iff_upPath (a : ParentMap G r) :
    Valid G r a ↔ ∀ x, ∃ k, UpPath (parent G r a) r r x k := by
  rw [valid_iff_reach G r a]
  constructor
  · intro h x
    obtain ⟨k, hk⟩ := depth_of_reach G r a (h x)
    exact ⟨k, (depth_iff_upPath G r a x k).mp hk⟩
  · intro h x
    obtain ⟨k, hk⟩ := h x
    exact reach_of_depth G r a ((depth_iff_upPath G r a x k).mpr hk)

/-- The labelled arc model and functional rerooting correspondence agree on
    validity. Both encodings are inverse once a chooses the specified root arc. -/
theorem aux_valid_iff_branch (x : {x : V // x ≠ r})
    (e : {e : E // G.head e = x.val}) (he : G.tail e.val = r)
    (z : V) (a : ParentMap G r) (ha : a x = e) :
    Valid (auxGraph G r z) x.val (toAux G r x.val z a) ↔
      Valid G r a ∧ ∃ k, UpPath (parent G r a) r x.val z k := by
  rw [valid_iff_upPath, valid_iff_upPath G r a]
  have heq : parent (auxGraph G r z) x.val (toAux G r x.val z a) =
      rerootBridge (parent G r a) r x.val z :=
    funext (aux_parent G r x.val z a)
  rw [heq]
  exact bridge_iff_old_valid_and_branch _ r x.val z (Ne.symm x.property) (by
    rw [parent_eq_tail G r a x, ha, he])

omit [DecidableEq V] in
theorem aux_root_forced (v z : V) (rv : r ≠ v)
    (b : ParentMap (auxGraph G r z) v) : (b ⟨r, rv⟩).val = .inr () := by
  have hp := (b ⟨r, rv⟩).property
  cases eq : (b ⟨r, rv⟩).val with
  | inl u =>
      rw [eq] at hp
      exact (u.property hp).elim
  | inr u => cases u; rfl

theorem aux_choice_eq_iff (v z : V) (a b : ParentMap G r)
    (y : {y : V // y ≠ v}) (hr : y.val ≠ r) :
    (toAux G r v z a y).val = (toAux G r v z b y).val ↔
    (a ⟨y.val, hr⟩).val = (b ⟨y.val, hr⟩).val := by
  simp [toAux, hr]

/-- Single exchanges on auxiliary labelled trees transfer to original trees,
    because the bridge is forced and the old root arc is fixed. -/
theorem fromAux_exchange (x : {x : V // x ≠ r})
    (e : {e : E // G.head e = x.val}) (z : V)
    (a b : ParentMap (auxGraph G r z) x.val)
    (h : Exchange (auxGraph G r z) x.val a b) :
    Exchange G r (fromAux G r x e z a) (fromAux G r x e z b) := by
  obtain ⟨y, hy, hz⟩ := h
  have hr : y.val ≠ r := by
    intro eq
    have ey : y = (⟨r, Ne.symm x.property⟩ : {x' : V // x' ≠ x.val}) := Subtype.ext eq
    rw [ey, aux_root_forced G r x.val z (Ne.symm x.property) a,
      aux_root_forced G r x.val z (Ne.symm x.property) b] at hy
    exact hy rfl
  refine ⟨⟨y.val,hr⟩, ?_, ?_⟩
  · intro eq
    apply hy
    have eq' := (aux_choice_eq_iff G r x.val z (fromAux G r x e z a)
      (fromAux G r x e z b) y hr).mpr eq
    simpa only [to_from_aux] using eq'
  · intro u hu
    by_cases hv : u.val = x.val
    · have eq : u = x := Subtype.ext hv
      subst u
      rw [chosen_at_fromAux G r x e z a, chosen_at_fromAux G r x e z b]
    · let w : {v : V // v ≠ x.val} := ⟨u.val, hv⟩
      have hw : w ≠ y := by
        intro h
        apply hu
        exact Subtype.ext (congrArg (fun v : {a : V // a ≠ x.val} => v.val) h)
      have eq' := hz w hw
      have hh := (aux_choice_eq_iff G r x.val z (fromAux G r x e z a)
        (fromAux G r x e z b) w u.property)
      rw [to_from_aux, to_from_aux] at hh
      exact hh.mp eq'

theorem toAux_exchange (x : {x : V // x ≠ r})
    (e : {e : E // G.head e = x.val}) (z : V)
    (a b : ParentMap G r) (ha : a x = e) (hb : b x = e)
    (h : Exchange G r a b) :
    Exchange (auxGraph G r z) x.val (toAux G r x.val z a) (toAux G r x.val z b) := by
  obtain ⟨y, hy, hz⟩ := h
  have hx : y.val ≠ x.val := by
    intro eq
    have ey : y = x := Subtype.ext eq
    rw [ey, ha, hb] at hy
    exact hy rfl
  refine ⟨⟨y.val, hx⟩, ?_, ?_⟩
  · intro he
    apply hy
    exact (aux_choice_eq_iff G r x.val z a b ⟨y.val,hx⟩ y.property).mp he
  · intro w hw
    by_cases hr : w.val = r
    · have eq : w = (⟨r, Ne.symm x.property⟩ : {v : V // v ≠ x.val}) := Subtype.ext hr
      rw [eq, aux_root_forced G r x.val z (Ne.symm x.property),
        aux_root_forced G r x.val z (Ne.symm x.property)]
    · let t : {v : V // v ≠ r} := ⟨w.val, hr⟩
      have ht : t ≠ y := by
        intro h
        apply hw
        exact Subtype.ext (congrArg (fun v : {a : V // a ≠ r} => v.val) h)
      exact (aux_choice_eq_iff G r x.val z a b w hr).mpr (hz t ht)


end ArcBridge


section AuxEmpty

variable [DecidableEq V]

theorem avoid_or_branch (a : ParentMap G r) (x : {x : V // x ≠ r})
    (z : V) (h : Reach G r a z) :
    Avoid G r a x z ∨ ∃ k, UpPath (parent G r a) r x.val z k := by
  induction h with
  | root => exact Or.inl .root
  | step y hy ih =>
      by_cases hxy : y = x
      · subst y
        exact Or.inr ⟨0, .stop⟩
      · cases ih with
        | inl hh => exact Or.inl (.step y hxy hh)
        | inr hh =>
            obtain ⟨k, hk⟩ := hh
            refine Or.inr ⟨k + 1, .step y.val y.property ?_⟩
            simpa only [parent_eq_tail G r a y] using hk

theorem noAux_condition_of_empty (x : {x : V // x ≠ r})
    (e f : {e : E // G.head e = x.val}) (he : G.tail e.val = r)
    (empty : ¬ ∃ b : ParentMap (auxGraph G r (G.tail f.val)) x.val,
      Valid (auxGraph G r (G.tail f.val)) x.val b)
    (a : ParentMap G r) (ha : Valid G r a) (hax : a x = e) :
    Valid G r (replace G r a x f) := by
  let z := G.tail f.val
  have hz := (valid_iff_reach G r a).mp ha z
  cases avoid_or_branch G r a x z hz with
  | inl h => exact valid_replace_of_avoid G r a x f ha h
  | inr h =>
      exact (empty ⟨toAux G r x.val z a,
        (aux_valid_iff_branch G r x e he z a hax).mpr ⟨ha, h⟩⟩).elim

/-- Exact cyclic induction branch when auxiliary graph has no arborescence,
    rather than an externally assumed replacement condition. -/
theorem noAuxGraph_lists_all [DecidableEq E]
    (x : {x : V // x ≠ r}) (f e : {e : E // G.head e = x.val})
    (hfe : f ≠ e) (he : G.tail e.val = r) (path : List E)
    (a : ParentMap G r) (rest : List (ParentMap G r))
    (first : Extends G r a path) (uq : (a :: rest).Nodup)
    (covers : ∀ q, q ∈ a :: rest ↔ Valid G r q ∧ q x ≠ e)
    (steps : Adjacent (Exchange G r) (a :: rest))
    (empty : ¬ ∃ b : ParentMap (auxGraph G r (G.tail f.val)) x.val,
      Valid (auxGraph G r (G.tail f.val)) x.val b) :
    ∃ l, ListsAll G r path l :=
  noAux_lists_all G r x f e hfe he path a rest first uq covers steps
    (noAux_condition_of_empty G r x e f he empty)

theorem not_branch_of_avoid (a : ParentMap G r) (x : {x : V // x ≠ r}) {z : V}
    (h : Avoid G r a x z) : ¬ ∃ k, UpPath (parent G r a) r x.val z k := by
  induction h with
  | root =>
      intro u
      obtain ⟨k, hk⟩ := u
      rcases upPath_view _ r x.val r k hk with hs | ⟨j, h, _, _⟩
      · exact x.property hs.1.symm
      · exact h rfl
  | step y hy h ih =>
      intro u
      obtain ⟨k, hk⟩ := u
      rcases upPath_view _ r x.val y.val k hk with hs | ⟨j, _, _, hh⟩
      · exact hy (Subtype.ext hs.1)
      · exact ih ⟨j, by simpa only [parent_eq_tail G r a y] using hh⟩

/-- Original valid e-trees split exactly into doubled rows (f replacement
    remains valid) and auxiliary trees (reroot encoding is valid). -/
theorem e_tree_row_iff_not_aux (x : {x : V // x ≠ r})
    (e f : {e : E // G.head e = x.val}) (he : G.tail e.val = r)
    (a : ParentMap G r) (ha : Valid G r a) (hec : a x = e) :
    Valid G r (replace G r a x f) ↔
      ¬ Valid (auxGraph G r (G.tail f.val)) x.val
        (toAux G r x.val (G.tail f.val) a) := by
  rw [valid_replace_iff_avoid G r a x f ha, aux_valid_iff_branch G r x e he _ a hec]
  constructor
  · intro h hc
    exact not_branch_of_avoid G r a x h hc.2
  · intro h
    rcases avoid_or_branch G r a x _ ((valid_iff_reach G r a).mp ha _) with hh | hc
    · exact hh
    · exact (h ⟨ha, hc⟩).elim


end AuxEmpty


section ReferenceSeam

variable [DecidableEq V]

theorem chosen_after_replace_away (a : ParentMap G r) (x : {x : V // x ≠ r})
    (e : {e : E // G.head e = x.val}) {h : E}
    (different : G.head h ≠ x.val) (chosen : Chosen G r a h) :
    Chosen G r (replace G r a x e) h := by
  obtain ⟨y, hy⟩ := chosen
  have hne : y ≠ x := by
    intro eq
    subst y
    exact different (hy ▸ (a x).property)
  exact ⟨y, (congrArg Subtype.val (replace_away G r a x e y hne)).trans hy⟩

theorem chosen_after_replace_at (a : ParentMap G r) (x : {x : V // x ≠ r})
    (e : {e : E // G.head e = x.val}) : Chosen G r (replace G r a x e) e.val :=
  ⟨x, congrArg Subtype.val (replace_at G r a x e)⟩

omit [DecidableEq V] in
theorem avoid_along_walk (a : ParentMap G r) (cut : {x : V // x ≠ r})
    {s t : V} {es : List E} (walk : Walk G s t es)
    (start : Avoid G r a cut s)
    (chosen : ∀ e ∈ es, Chosen G r a e)
    (different : ∀ e ∈ es, G.head e ≠ cut.val) :
    Avoid G r a cut t := by
  induction walk with
  | nil _ => exact start
  | cons e h ih =>
      have hc := chosen e List.mem_cons_self
      have hd := different e List.mem_cons_self
      apply ih ?_ (fun e he => chosen e (List.mem_cons_of_mem _ he))
        (fun e he => different e (List.mem_cons_of_mem _ he))
      obtain ⟨y, rfl⟩ := hc
      have hy : y ≠ cut := fun eq => hd ((a y).property.trans (congrArg Subtype.val eq))
      simpa only [(a y).property] using (Avoid.step y hy start : Avoid G r a cut y.val)

omit [DecidableEq V] in
theorem chosen_of_arc_at (a : ParentMap G r) (y : {x : V // x ≠ r})
    (g : {e : E // G.head e = y.val}) (h : a y = g) : Chosen G r a g.val :=
  ⟨y, congrArg Subtype.val h⟩

/-- The repair part of a reference seam. The rerooted path constructor must
    supply an auxiliary endpoint which already contains pre and post, leaving
    only pivotArc missing. Installing pivotArc reaches the correct row copy
    and restores the original reference walk. -/
theorem reference_seam_repair
    (x y : {x : V // x ≠ r}) (hxy : x ≠ y)
    (e f : {e : E // G.head e = x.val}) (g : {e : E // G.head e = y.val})
    (a : ParentMap G r) (ha : Valid G r a) (hax : a x = e) (hy : a y ≠ g)
    (pre post : List E)
    (preWalk : Walk G r (G.tail g.val) pre)
    (postWalk : Walk G y.val (G.tail f.val) post)
    (preChosen : Extends G r a pre) (postChosen : Extends G r a post)
    (notPreY : ∀ h ∈ pre, G.head h ≠ y.val)
    (notPostY : ∀ h ∈ post, G.head h ≠ y.val)
    (notX : ∀ h ∈ pre ++ g.val :: post, G.head h ≠ x.val) :
    ∃ row : ParentMap G r, Valid G r row ∧ row x = f ∧
      Extends G r row (pre ++ g.val :: post) ∧
      Exchange G r a (replace G r row x e) := by
  let s := replace G r a y g
  have hs : Valid G r s := valid_replace_of_avoid G r a y g ha
    (avoid_along_walk G r a y preWalk .root preChosen notPreY)
  have spre : Extends G r s pre := fun h hh =>
    chosen_after_replace_away G r a y g (notPreY h hh) (preChosen h hh)
  have spost : Extends G r s post := fun h hh =>
    chosen_after_replace_away G r a y g (notPostY h hh) (postChosen h hh)
  have sg : Chosen G r s g.val := chosen_after_replace_at G r a y g
  have extS : Extends G r s (pre ++ g.val :: post) := by
    intro h hh
    rcases List.mem_append.mp hh with hpre | hpost
    · exact spre h hpre
    · rcases List.mem_cons.mp hpost with eq | hm
      · subst h
        exact sg
      · exact spost h hm
  have sx : s x = e := (replace_away G r a y g x hxy).trans hax
  have pr : Avoid G r s x (G.tail g.val) :=
    avoid_along_walk G r s x preWalk .root spre
      (fun h hh => notX h (List.mem_append.mpr (Or.inl hh)))
  have pg : Avoid G r s x y.val := by
    have hsy : s y = g := replace_at G r a y g
    exact .step y (Ne.symm hxy) (by simpa only [hsy] using pr)
  have pz : Avoid G r s x (G.tail f.val) :=
    avoid_along_walk G r s x postWalk pg spost
      (fun h hh => notX h (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hh))))
  let row := replace G r s x f
  refine ⟨row, valid_replace_of_avoid G r s x f hs pz, replace_at G r s x f,
    fun h hh => chosen_after_replace_away G r s x f (notX h hh) (extS h hh), ?_⟩
  have back : replace G r row x e = s := by
    rw [← sx]
    exact replace_restore G r s x f
  rw [back]
  exact exchange_replace G r a y g (fun h => hy (Subtype.ext h))

end ReferenceSeam


section FeasiblePath

theorem walk_append {s t u : V} {es fs : List E}
    (one : Walk G s t es) (two : Walk G t u fs) : Walk G s u (es ++ fs) := by
  induction one with
  | nil y => exact two
  | cons e h ih => exact .cons e (ih two)

theorem walk_vertices {s t : V} {es : List E} (w : Walk G s t es) :
    es.map G.tail ++ [t] = s :: es.map G.head := by
  induction w with
  | nil x => rfl
  | cons e h ih =>
      simp only [List.map_cons, List.cons_append, ih]

variable [DecidableEq V]

theorem extend_walk_prefix
    (pre suf : List E) (s t : V)
    (wpre : Walk G r s pre) (wsuf : Walk G s t suf)
    (simple : (r :: (pre ++ suf).map G.head).Nodup)
    (a : ParentMap G r) (ha : Valid G r a) (done : Extends G r a pre) :
    ∃ b : ParentMap G r, Valid G r b ∧ Extends G r b (pre ++ suf) := by
  induction suf generalizing pre s a with
  | nil => exact ⟨a, ha, by simpa using done⟩
  | cons e suf ih =>
      cases wsuf with
      | cons e wtail =>
          have hn := List.nodup_cons.mp simple
          have root_ne : G.head e ≠ r := by
            intro eq
            apply hn.1
            rw [← eq]
            exact List.mem_map.mpr ⟨e, List.mem_append.mpr (Or.inr List.mem_cons_self), rfl⟩
          let x : {v : V // v ≠ r} := ⟨G.head e, root_ne⟩
          let g : {e : E // G.head e = x.val} := ⟨e, rfl⟩
          have prev : ∀ f ∈ pre, G.head f ≠ x.val := by
            have hm := hn.2
            rw [List.map_append, List.Nodup, List.pairwise_append] at hm
            intro f hf
            exact hm.2.2 (G.head f) (List.mem_map.mpr ⟨f,hf,rfl⟩)
              (G.head e) (List.mem_map.mpr ⟨e,List.mem_cons_self,rfl⟩)
          have targetAvoid : Avoid G r a x (G.tail e) :=
            avoid_along_walk G r a x wpre .root done prev
          let a' := replace G r a x g
          have hvalid : Valid G r a' := valid_replace_of_avoid G r a x g ha targetAvoid
          have hChosen : Extends G r a' (pre ++ [e]) := by
            intro f hf
            rcases List.mem_append.mp hf with hm | eq
            · exact chosen_after_replace_away G r a x g (prev f hm) (done f hm)
            · obtain rfl := List.mem_singleton.mp eq
              exact chosen_after_replace_at G r a x g
          have hwalk : Walk G r (G.head e) (pre ++ [e]) :=
            walk_append G wpre (.cons e (.nil (G.head e)))
          have hsimple : (r :: ((pre ++ [e]) ++ suf).map G.head).Nodup := by
            simpa only [List.append_assoc, List.singleton_append] using simple
          obtain ⟨b, hb, hbe⟩ := ih (pre ++ [e]) (G.head e) hwalk wtail
            hsimple a' hvalid hChosen
          exact ⟨b, hb, by simpa only [List.append_assoc, List.singleton_append] using hbe⟩

/-- In any graph with a rooted spanning arborescence, every prescribed simple
    directed root path extends to a rooted spanning arborescence. -/
theorem feasible_root_path (a : ParentMap G r) (ha : Valid G r a)
    (p : List E) (hp : RootPath G r p) :
    ∃ b : ParentMap G r, Valid G r b ∧ Extends G r b p := by
  obtain ⟨t, w, hs⟩ := hp
  rw [walk_vertices G w] at hs
  exact extend_walk_prefix G r [] p r t (.nil r) w hs a ha (by simp [Extends])

end FeasiblePath


section SelectedPath

theorem depth_selected_path (a : ParentMap G r) {z : V} {n : Nat}
    (d : Depth G r a z n) :
    ∃ es, Walk G r z es ∧ Extends G r a es ∧
      (r :: es.map G.head).Nodup ∧
      ∀ y ∈ r :: es.map G.head, ∃ k, k ≤ n ∧ Depth G r a y k := by
  induction d with
  | root =>
      refine ⟨[], .nil r, by simp [Extends], by simp, ?_⟩
      intro y hy
      have eq : y = r := List.mem_singleton.mp hy
      subst y
      exact ⟨0, Nat.le_refl 0, .root⟩
  | @step x n d ih =>
      obtain ⟨es, w, chosen, uniq, dep⟩ := ih
      refine ⟨es ++ [(a x).val], ?_, ?_, ?_, ?_⟩
      · have step : Walk G (G.tail (a x).val) (G.head (a x).val) [(a x).val] :=
          .cons _ (.nil _)
        simpa only [(a x).property] using walk_append G w step
      · intro e he
        rcases List.mem_append.mp he with hm | hm
        · exact chosen e hm
        · have eq := List.mem_singleton.mp hm
          subst e
          exact ⟨x, rfl⟩
      · rw [List.map_append, List.map_cons, List.map_nil, (a x).property]
        change ((r :: es.map G.head) ++ [x.val]).Nodup
        rw [List.Nodup, List.pairwise_append]
        refine ⟨uniq, by simp, ?_⟩
        intro y hy v hv he
        have eq := List.mem_singleton.mp hv
        rw [eq] at he
        subst y
        obtain ⟨k, le, hk⟩ := dep x.val hy
        have hh := depth_unique G r a hk (.step x d)
        omega
      · intro y hy
        rw [List.map_append, List.map_cons, List.map_nil, (a x).property] at hy
        change y ∈ (r :: es.map G.head) ++ [x.val] at hy
        rcases List.mem_append.mp hy with hm | hm
        · obtain ⟨k, le, hk⟩ := dep y hm
          exact ⟨k, Nat.le_trans le (Nat.le_succ n), hk⟩
        · have eq := List.mem_singleton.mp hm
          subst y
          exact ⟨n + 1, Nat.le_refl _, .step x d⟩

/-- Each vertex of a valid parent map has a selected simple root path. -/
theorem selected_root_path [DecidableEq V] (a : ParentMap G r) (ha : Valid G r a) (z : V) :
    ∃ es, Walk G r z es ∧ Extends G r a es ∧ (es.map G.tail ++ [z]).Nodup := by
  obtain ⟨n, hn⟩ := depth_of_reach G r a ((valid_iff_reach G r a).mp ha z)
  obtain ⟨es, w, hs, hu, _⟩ := depth_selected_path G r a hn
  exact ⟨es, w, hs, (walk_vertices G w).symm ▸ hu⟩

end SelectedPath


section WalkSplits

theorem first_entry {s t : V} {es : List E} (w : Walk G s t es)
    (P : V → Prop) (target : P t) :
    ∃ (j : V) (pre suf : List E), es = pre ++ suf ∧
      Walk G s j pre ∧ Walk G j t suf ∧ P j ∧
      ∀ x ∈ pre.map G.tail, ¬ P x := by
  classical
  induction w with
  | nil x => exact ⟨x, [], [], rfl, .nil x, .nil x, target, by simp⟩
  | @cons e y es h ih =>
      by_cases hp : P (G.tail e)
      · exact ⟨G.tail e, [], e :: es, rfl, .nil _, .cons e h, hp, by simp⟩
      · obtain ⟨j, pre, suf, eq, hpre, hsuf, hj, hdis⟩ := ih target
        exact ⟨j, e :: pre, suf, congrArg (List.cons e) eq, .cons e hpre, hsuf, hj, by
          intro x hx
          rcases List.mem_cons.mp hx with eq | hm
          · exact eq.symm ▸ hp
          · exact hdis x hm⟩

theorem split_walk_at_head {s t : V} {es : List E} (w : Walk G s t es)
    (j : V) (found : j ∈ es.map G.head) :
    ∃ (e : E) (pre post : List E),
      es = pre ++ e :: post ∧ G.head e = j ∧
        Walk G s (G.tail e) pre ∧ Walk G j t post := by
  induction w with
  | nil _ => simp at found
  | cons a h ih =>
      rcases List.mem_cons.mp found with ha | hm
      · exact ⟨a, [], _, rfl, ha.symm, .nil _, ha.symm ▸ h⟩
      · obtain ⟨e, pre, post, eq, he, hpre, hpost⟩ := ih hm
        exact ⟨e, a :: pre, post, congrArg (List.cons a) eq, he, .cons a hpre, hpost⟩

end WalkSplits


section LiftReference

variable [DecidableEq V]

def liftArc (h : E) : AuxArc G r :=
  if hr : G.head h ≠ r then .inl ⟨h, hr⟩ else .inr ()

theorem map_lift_tail (z : V) (es : List E) (hr : ∀ e ∈ es, G.head e ≠ r) :
    (es.map (liftArc G r)).map (auxGraph G r z).tail = es.map G.tail := by
  induction es with
  | nil => rfl
  | cons e es ih =>
      have he := hr e List.mem_cons_self
      simp only [List.map_cons, liftArc, dif_pos he, auxGraph, Sum.elim_inl]
      have ht := ih (fun f hf => hr f (List.mem_cons_of_mem _ hf))
      exact congrArg (List.cons (G.tail e)) ht

theorem walk_lift (z : V) {s t : V} {es : List E} (w : Walk G s t es)
    (hr : ∀ e ∈ es, G.head e ≠ r) : Walk (auxGraph G r z) s t (es.map (liftArc G r)) := by
  induction w with
  | nil x => exact .nil x
  | cons e w ih =>
      have he := hr e List.mem_cons_self
      have htail := ih (fun f hf => hr f (List.mem_cons_of_mem _ hf))
      simpa only [List.map_cons, liftArc, dif_pos he] using
        (Walk.cons (G := auxGraph G r z) (Sum.inl ⟨e, he⟩) htail)

omit [DecidableEq V] in
theorem simple_aux_no_old_root (x : {x : V // x ≠ r}) (z : V)
    (es : List (AuxArc G r))
    (simple : (es.map (auxGraph G r z).tail ++ [z]).Nodup) :
    r ∉ x.val :: es.map (auxGraph G r z).head := by
  intro hm
  rcases List.mem_cons.mp hm with hm | hm
  · exact x.property hm.symm
  · obtain ⟨e, he, hr⟩ := List.mem_map.mp hm
    cases e with
    | inl e => exact e.property hr
    | inr u =>
        have hbad : z ∈ es.map (auxGraph G r z).tail := List.mem_map.mpr ⟨.inr u, he, rfl⟩
        rw [List.Nodup, List.pairwise_append] at simple
        exact simple.2.2 _ hbad _ List.mem_cons_self rfl

theorem chosen_lift_to_original
    (x : {x : V // x ≠ r}) (e : {e : E // G.head e = x.val}) (z : V)
    (b : ParentMap (auxGraph G r z) x.val) (g : E) (hr : G.head g ≠ r)
    (hc : Chosen (auxGraph G r z) x.val b (liftArc G r g)) :
    Chosen G r (fromAux G r x e z b) g := by
  obtain ⟨y, hy⟩ := hc
  have eq : (b y).val = .inl ⟨g, hr⟩ := by simpa [liftArc, hr] using hy
  have ident : y.val = G.head g := by
    have hp := (b y).property
    rw [eq] at hp
    exact hp.symm
  have hr' : y.val ≠ r := ident.symm ▸ hr
  refine ⟨⟨y.val, hr'⟩, ?_⟩
  have hread := readOriginal_of_inl G r x.val z b y.val y.property hr'
    ⟨g, hr⟩ eq
  change (fromAux G r x e z b ⟨y.val, hr'⟩).val = g
  simpa only [fromAux, dif_neg y.property] using hread

end LiftReference


section PinnedEndpoint

theorem walk_endpoint_mem {s t : V} {es : List E} (w : Walk G s t es) :
    t ∈ s :: es.map G.head := by
  rw [← walk_vertices G w]
  exact List.mem_append.mpr (Or.inr List.mem_cons_self)

variable [DecidableEq V]

/-- Build the auxiliary prescribed path: go to the first intersection with B;
    traverse B's suffix, the forced bridge, and B's prefix, omitting its pivot
    arc. The returned path is simple and contains the needed original arcs. -/
theorem pinned_aux_path (x : {x : V // x ≠ r}) (z : V)
    (B : List E) (wB : Walk G r z B) (simpleB : (r :: B.map G.head).Nodup)
    (b : ParentMap (auxGraph G r z) x.val) (hb : Valid (auxGraph G r z) x.val b) :
    ∃ (g : E) (pre post : List E) (P : List (AuxArc G r)),
      B = pre ++ g :: post ∧ G.head g ≠ r ∧
      Walk G r (G.tail g) pre ∧ Walk G (G.head g) z post ∧
      RootPath (auxGraph G r z) x.val P ∧
      ∀ e ∈ pre ++ post, liftArc G r e ∈ P := by
  let H := auxGraph G r z
  obtain ⟨Q, wQ, _, simpleQ⟩ := selected_root_path H x.val b hb z
  let hits := fun j => j ∈ r :: B.map G.head
  obtain ⟨j, A, rest, decomp, wA, _, hj, before⟩ :=
    first_entry H wQ hits (walk_endpoint_mem G wB)
  have hjQ := walk_endpoint_mem H wA
  have hjr : j ≠ r := by
    intro eq
    subst j
    apply simple_aux_no_old_root G r x z Q simpleQ
    rw [decomp, List.map_append]
    rcases List.mem_cons.mp hjQ with hr | hm
    · exact List.mem_cons.mpr (Or.inl hr)
    · exact List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inl hm)))
  have hjB : j ∈ B.map G.head := (List.mem_cons.mp hj).resolve_left hjr
  obtain ⟨g, pre, post, splitB, gj, preWalk, postWalk⟩ :=
    split_walk_at_head G wB j hjB
  have allNoR : ∀ e ∈ B, G.head e ≠ r := by
    intro e he hr
    have hm : G.head e ∈ B.map G.head := List.mem_map.mpr ⟨e, he, rfl⟩
    exact (List.nodup_cons.mp simpleB).1 (hr ▸ hm)
  have noPre : ∀ e ∈ pre, G.head e ≠ r := fun e he => allNoR e
    (splitB.symm ▸ List.mem_append.mpr (Or.inl he))
  have noPost : ∀ e ∈ post, G.head e ≠ r := fun e he => allNoR e
    (splitB.symm ▸ List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ he)))
  let fake : AuxArc G r := .inr ()
  let P := A ++ post.map (liftArc G r) ++ [fake] ++ pre.map (liftArc G r)
  have bridge : Walk H z r [fake] := Walk.cons fake (Walk.nil r)
  have auxpre := walk_lift G r z preWalk noPre
  have auxpost := walk_lift G r z postWalk noPost
  have wP : Walk H x.val (G.tail g) P :=
    walk_append H (walk_append H (walk_append H (gj.symm ▸ wA) auxpost) bridge) auxpre
  refine ⟨g,pre,post,P,splitB,gj.symm ▸ hjr,preWalk,gj.symm ▸ postWalk,⟨G.tail g,wP,?_⟩,?_⟩
  · let L := pre.map G.tail ++ [G.tail g]
    let R := post.map G.tail ++ [z]
    have hlr : (L ++ R).Nodup := by
      rw [← walk_vertices G wB, splitB] at simpleB
      simpa only [L,R,List.map_append,List.map_cons,List.append_assoc,
        List.singleton_append] using simpleB
    have hrl : (R ++ L).Nodup := List.pairwise_append_comm
      (fun h => Ne.symm h) |>.mp hlr
    have ha : (A.map H.tail).Nodup := by
      rw [decomp, List.map_append] at simpleQ
      rw [List.append_assoc, List.Nodup, List.pairwise_append] at simpleQ
      exact simpleQ.1
    have hdis : ∀ a ∈ A.map H.tail, ∀ b ∈ R ++ L, a ≠ b := by
      intro y hy t ht eq
      subst t
      apply before y hy
      change y ∈ r :: B.map G.head
      rw [← walk_vertices G wB, splitB]
      have hmem := List.mem_append.mp ht
      exact by
        have hm : y ∈ L ++ R := List.mem_append.mpr hmem.symm
        simpa only [L,R,List.map_append,List.map_cons,List.append_assoc,
          List.singleton_append] using hm
    have hnodup : (A.map H.tail ++ (R ++ L)).Nodup :=
      List.pairwise_append.mpr ⟨ha, hrl, hdis⟩
    simpa only [P,H,L,R,List.map_append,List.map_cons,List.map_nil,
      map_lift_tail G r z post noPost,map_lift_tail G r z pre noPre,
      List.append_assoc,List.singleton_append] using hnodup
  · intro e he
    rcases List.mem_append.mp he with hp | hs
    · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨e,hp,rfl⟩))
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr
        (Or.inr (List.mem_map.mpr ⟨e,hs,rfl⟩))))))
end PinnedEndpoint


section SeamForReference

variable [DecidableEq V]

/-- Given any nonempty auxiliary arborescence family and a simple original
    root-to-z reference path avoiding x, one can prescribe a simple auxiliary
    root path such that *every* auxiliary tree extending it has a same-head
    edge into a doubled row retaining the entire reference path. -/
theorem seam_for_reference
    (x : {x : V // x ≠ r}) (e f : {e : E // G.head e = x.val})
    (he : G.tail e.val = r)
    (B : List E) (rwB : Walk G r (G.tail f.val) B) (simple : (r :: B.map G.head).Nodup)
    (avoidX : ∀ g ∈ B, G.head g ≠ x.val)
    (aux : ∃ b : ParentMap (auxGraph G r (G.tail f.val)) x.val,
      Valid (auxGraph G r (G.tail f.val)) x.val b) :
    ∃ P, RootPath (auxGraph G r (G.tail f.val)) x.val P ∧
      ∀ b : ParentMap (auxGraph G r (G.tail f.val)) x.val,
        Valid (auxGraph G r (G.tail f.val)) x.val b →
        Extends (auxGraph G r (G.tail f.val)) x.val b P →
        ∃ row : ParentMap G r, Valid G r row ∧ row x = f ∧ Extends G r row B ∧
          Exchange G r (fromAux G r x e (G.tail f.val) b) (replace G r row x e) := by
  let z := G.tail f.val
  obtain ⟨b, hb⟩ := aux
  obtain ⟨g, pre, post, P, eqB, gr, wp, ws, hp, saved⟩ :=
    pinned_aux_path G r x z B rwB simple b hb
  let y : {v : V // v ≠ r} := ⟨G.head g, gr⟩
  let pivot : {e : E // G.head e = y.val} := ⟨g, rfl⟩
  have gy : g ∈ B := by rw [eqB]; exact List.mem_append.mpr (Or.inr List.mem_cons_self)
  have hxy : x ≠ y := fun eq => avoidX g gy (congrArg Subtype.val eq.symm)
  have hr : ∀ t ∈ B, G.head t ≠ r := by
    intro t ht hr
    exact (List.nodup_cons.mp simple).1 (hr ▸ List.mem_map.mpr ⟨t,ht,rfl⟩)
  have hheads := (List.nodup_cons.mp simple).2
  rw [eqB, List.map_append, List.map_cons, List.Nodup, List.pairwise_append] at hheads
  have notPreY : ∀ h ∈ pre, G.head h ≠ y.val := by
    intro h hh
    exact hheads.2.2 _ (List.mem_map.mpr ⟨h,hh,rfl⟩) (G.head g) List.mem_cons_self
  have notPostY : ∀ h ∈ post, G.head h ≠ y.val := by
    intro h hh eq
    change G.head h = G.head g at eq
    have hm : G.head h ∈ post.map G.head := List.mem_map.mpr ⟨h,hh,rfl⟩
    exact (List.nodup_cons.mp hheads.2.1).1 (eq ▸ hm)
  refine ⟨P,hp,?_⟩
  intro b' hb' hx'
  let a := fromAux G r x e z b'
  have ax : a x = e := chosen_at_fromAux G r x e z _
  have haAux : Valid (auxGraph G r z) x.val (toAux G r x.val z a) := by
    simpa only [a, to_from_aux] using hb'
  obtain ⟨ha, branch⟩ := (aux_valid_iff_branch G r x e he z a ax).mp haAux
  have allChosen : Extends G r a (pre ++ post) := by
    intro h hm
    have hB : h ∈ B := by
      rw [eqB]
      rcases List.mem_append.mp hm with h | h
      · exact List.mem_append.mpr (Or.inl h)
      · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ h))
    exact chosen_lift_to_original G r x e z b' h (hr h hB) (hx' _ (saved h hm))
  have preExt : Extends G r a pre := fun h hh => allChosen h (List.mem_append.mpr (Or.inl hh))
  have postExt : Extends G r a post := fun h hh => allChosen h (List.mem_append.mpr (Or.inr hh))
  have hmissing : a y ≠ pivot := by
    intro eq
    have ag : Chosen G r a g := chosen_of_arc_at G r a y pivot eq
    have wz := avoid_along_walk G r a x rwB .root (by
      intro h hh
      rw [eqB] at hh
      rcases List.mem_append.mp hh with hpre | hpost
      · exact preExt h hpre
      · rcases List.mem_cons.mp hpost with e | hpost
        · subst h
          exact ag
        · exact postExt h hpost) avoidX
    exact not_branch_of_avoid G r a x wz branch
  have noX := eqB ▸ avoidX
  obtain ⟨row,hrow,hf,hB,adj⟩ :=
    reference_seam_repair G r x y hxy e f pivot a ha ax hmissing
      pre post wp ws preExt postExt notPreY notPostY noX
  exact ⟨row,hrow,hf,eqB.symm ▸ hB,adj⟩

end SeamForReference


section ExactReference

theorem chosen_walk_depth (a : ParentMap G r) {s t : V} {es : List E} {k : Nat}
    (w : Walk G s t es) (start : Depth G r a s k) (chosen : Extends G r a es) :
    Depth G r a t (k + es.length) ∧
      ∀ y ∈ es.map G.head, ∃ d, d ≤ k + es.length ∧ Depth G r a y d := by
  induction w generalizing k with
  | nil x =>
      exact ⟨start, by simp⟩
  | @cons e z es w ih =>
      obtain ⟨y, rfl⟩ := chosen e List.mem_cons_self
      have hd : Depth G r a (G.head (a y).val) (k + 1) := by
        simpa only [(a y).property] using (Depth.step y start : Depth G r a y.val (k + 1))
      have tailC : Extends G r a es :=
        fun e he => chosen e (List.mem_cons_of_mem _ he)
      obtain ⟨tailD, tailAll⟩ := ih hd tailC
      have arith : k + 1 + es.length = k + ((a y).val :: es).length := by
        simp only [List.length_cons]
        omega
      refine ⟨arith ▸ tailD, ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with eq | hm
      · subst j
        exact ⟨k+1, by simp only [List.length_cons]; omega, hd⟩
      · obtain ⟨m, hm, hd⟩ := tailAll j hm
        exact ⟨m, arith ▸ hm, hd⟩

theorem row_reference_avoids_head
    (x : {x : V // x ≠ r}) (f : {e : E // G.head e = x.val})
    (a : ParentMap G r) (ax : a x = f) (B : List E)
    (w : Walk G r (G.tail f.val) B) (chosen : Extends G r a B) :
    ∀ g ∈ B, G.head g ≠ x.val := by
  obtain ⟨hd, hAll⟩ := chosen_walk_depth G r a w (Depth.root) chosen
  have hx : Depth G r a x.val (B.length + 1) := Depth.step x (by
    rw [ax]
    simpa only [Nat.zero_add] using hd)
  intro g hg eq
  have hm : G.head g ∈ B.map G.head := List.mem_map.mpr ⟨g, hg, rfl⟩
  obtain ⟨m, le, hm⟩ := hAll _ hm
  have h := depth_unique G r a (eq ▸ hm) hx
  omega

/-- Exact reference-choosing interface used by the manuscript, with reference
    path B supplied by an existing f-row. -/
theorem seam_for_row_reference [DecidableEq V]
    (x : {x : V // x ≠ r}) (e f : {e : E // G.head e = x.val})
    (he : G.tail e.val = r)
    (B : List E) (rwB : Walk G r (G.tail f.val) B) (simple : (r :: B.map G.head).Nodup)
    (row0 : ParentMap G r) (hrow0 : row0 x = f) (hB : Extends G r row0 B)
    (aux : ∃ b : ParentMap (auxGraph G r (G.tail f.val)) x.val,
      Valid (auxGraph G r (G.tail f.val)) x.val b) :
    ∃ P, RootPath (auxGraph G r (G.tail f.val)) x.val P ∧
      ∀ b : ParentMap (auxGraph G r (G.tail f.val)) x.val,
        Valid (auxGraph G r (G.tail f.val)) x.val b →
        Extends (auxGraph G r (G.tail f.val)) x.val b P →
        ∃ row : ParentMap G r, Valid G r row ∧ row x = f ∧ Extends G r row B ∧
          Exchange G r (fromAux G r x e (G.tail f.val) b) (replace G r row x e) :=
  seam_for_reference G r x e f he B rwB simple
    (row_reference_avoids_head G r x f row0 hrow0 B rwB hB) aux

end ExactReference


section ReservedSegment

variable {A : Type u}

theorem adjacent_append_parts {R : A → A → Prop} (l t : List A)
    (h : Adjacent R (l ++ t)) :
    Adjacent R l ∧ Adjacent R t ∧
      (∀ a b, l.getLast? = some a → t.head? = some b → R a b) := by
  induction l with
  | nil => exact ⟨trivial, h, fun _ _ h _ => by cases h⟩
  | cons a l ih =>
      cases l with
      | nil =>
          cases t with
          | nil => exact ⟨trivial, trivial, fun _ _ _ h => by cases h⟩
          | cons b t =>
              exact ⟨trivial,h.2,fun x y hx hy => by
                have hax : a = x := Option.some.inj hx
                have hby : b = y := Option.some.inj hy
                subst x
                subst y
                exact h.1⟩
      | cons b l =>
          obtain ⟨h1,h2,h3⟩ := ih h.2
          exact ⟨⟨h.1,h1⟩,h2,h3⟩

/-- Within a segment, visit either both copies at a rung or just the current
    track if the other copy has been reserved. -/
def reservedWalk (reserve : A → Bool) (b : Bool) : List A → List (Bool × A)
  | [] => []
  | a :: l =>
      if reserve a then (b,a) :: reservedWalk reserve b l
      else (b,a) :: (!b,a) :: reservedWalk reserve (!b) l

@[simp] theorem reservedHead (reserve : A → Bool) (b : Bool) (a : A) (l : List A) :
    (reservedWalk reserve b (a :: l)).head? = some (b,a) := by
  simp only [reservedWalk]
  split <;> rfl

theorem reserved_adjacent (reserve : A → Bool) (R : A → A → Prop)
    (b : Bool) (l : List A) (h : Adjacent R l) :
    Adjacent (ProductMove Ne R) (reservedWalk reserve b l) := by
  induction l generalizing b with
  | nil => trivial
  | cons a l ih =>
      by_cases hr : reserve a = true
      · rw [reservedWalk, if_pos hr]
        cases l with
        | nil => trivial
        | cons c l =>
          by_cases hc : reserve c = true
          · rw [reservedWalk, if_pos hc]
            exact ⟨Or.inr ⟨rfl,h.1⟩, by simpa only [reservedWalk, hc, if_true] using ih b h.2⟩
          · rw [reservedWalk, if_neg hc]
            exact ⟨Or.inr ⟨rfl,h.1⟩, by simpa only [reservedWalk, hc, if_false] using ih b h.2⟩
      · rw [reservedWalk, if_neg hr]
        have hg : ProductMove Ne R (b,a) (!b,a) :=
          Or.inl ⟨by change b ≠ !b; cases b <;> decide, rfl⟩
        cases l with
        | nil => exact ⟨hg,trivial⟩
        | cons c l =>
          by_cases hc : reserve c = true
          · rw [reservedWalk, if_pos hc]
            exact ⟨hg,Or.inr ⟨rfl,h.1⟩, by simpa only [reservedWalk, hc, if_true] using ih (!b) h.2⟩
          · rw [reservedWalk, if_neg hc]
            exact ⟨hg,Or.inr ⟨rfl,h.1⟩, by simpa only [reservedWalk, hc, if_false] using ih (!b) h.2⟩

def finalTrack (reserve : A → Bool) (b : Bool) : List A → Bool
  | [] => b
  | a :: l => finalTrack reserve (if reserve a then b else !b) l

theorem reserved_append (reserve : A → Bool) (b : Bool) (l t : List A) :
    reservedWalk reserve b (l ++ t) =
      reservedWalk reserve b l ++ reservedWalk reserve (finalTrack reserve b l) t := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih =>
      cases h : reserve a <;> simp [reservedWalk, finalTrack, h, ih]

theorem reserved_eq_rungZig (reserve : A → Bool) (b : Bool) (l : List A)
    (h : ∀ a ∈ l, reserve a = false) :
    reservedWalk reserve b l = rungZig b l := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih =>
      simp [reservedWalk, rungZig, h a List.mem_cons_self,
        ih _ (fun a ha => h a (List.mem_cons_of_mem _ ha))]

theorem reserved_eq_straight (reserve : A → Bool) (b : Bool) (l : List A)
    (h : ∀ a ∈ l, reserve a = true) :
    reservedWalk reserve b l = l.map (fun a => (b,a)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp [reservedWalk, h a List.mem_cons_self, ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]

theorem finalTrack_unreserved (reserve : A → Bool) (b : Bool) (l : List A)
    (h : ∀ a ∈ l, reserve a = false) : finalTrack reserve b l = flipCount b l.length := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih =>
      simp [finalTrack, flipCount, h a List.mem_cons_self,
        ih _ (fun a ha => h a (List.mem_cons_of_mem _ ha))]

theorem finalTrack_reserved (reserve : A → Bool) (b : Bool) (l : List A)
    (h : ∀ a ∈ l, reserve a = true) : finalTrack reserve b l = b := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp [finalTrack, h a List.mem_cons_self, ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]

theorem flipCount_neg (b : Bool) (n : Nat) :
    flipCount (!b) n = !(flipCount b n) := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
      rw [flipCount, flipCount, ih (!b)]

theorem flipCount_invol (b : Bool) (n : Nat) :
    flipCount (flipCount b n) n = b := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
      rw [flipCount, flipCount, ← flipCount_neg, ih]
      cases b <;> rfl

/-- Sufficient local condition from the reservation proof: when reserved rows
    form one consecutive interval, an independently chosen entrance traverses
    every other row on both tracks and just one designated track through the
    entire reserved interval. -/
theorem traverse_contiguous_reservation (reserve : A → Bool) (R : A → A → Prop)
    (desired : Bool) (pre mid post : List A)
    (adj : Adjacent R (pre ++ mid ++ post))
    (hpre : ∀ y ∈ pre, reserve y = false)
    (hmid : ∀ y ∈ mid, reserve y = true)
    (hpost : ∀ y ∈ post, reserve y = false) :
    ∃ l, Adjacent (ProductMove Ne R) l ∧
      l = rungZig (flipCount desired pre.length) pre ++
        mid.map (fun y => (desired,y)) ++ rungZig desired post := by
  let b := flipCount desired pre.length
  refine ⟨reservedWalk reserve b (pre ++ mid ++ post),
    reserved_adjacent reserve R b _ adj, ?_⟩
  rw [List.append_assoc, reserved_append, finalTrack_unreserved reserve b pre hpre]
  have he : flipCount b pre.length = desired := flipCount_invol desired _
  rw [he, reserved_append, finalTrack_reserved reserve desired mid hmid,
    reserved_eq_rungZig reserve b pre hpre, reserved_eq_straight reserve desired mid hmid,
    reserved_eq_rungZig reserve desired post hpost, List.append_assoc]

end ReservedSegment


section ReserveCoverage

variable {A : Type u}

theorem mem_straight (track : Bool) (p : Bool × A) (l : List A) :
    p ∈ l.map (fun a => (track,a)) ↔ p.1 = track ∧ p.2 ∈ l := by
  rcases p with ⟨b,x⟩
  constructor
  · intro h
    obtain ⟨a,ha,he⟩ := List.mem_map.mp h
    cases he
    exact ⟨rfl,ha⟩
  · intro h
    exact List.mem_map.mpr ⟨x,h.2,congrArg (fun b => (b,x)) h.1.symm⟩

def reserveCandidate (track : Bool) (pre mid post : List A) : List (Bool × A) :=
  rungZig (flipCount track pre.length) pre ++ mid.map (fun y => (track,y)) ++ rungZig track post

theorem reserveCandidate_mem (track : Bool) (pre mid post : List A)
    (hd : (pre ++ mid ++ post).Nodup) (p : Bool × A) :
    p ∈ reserveCandidate track pre mid post ↔
       p.2 ∈ pre ++ mid ++ post ∧ (p.2 ∈ mid → p.1 = track) := by
  have hdPre := List.pairwise_append.mp (List.pairwise_append.mp hd).1
  have hdPost := List.pairwise_append.mp hd
  simp only [reserveCandidate, List.mem_append, mem_rungZig, mem_straight]
  constructor
  · intro h
    rcases h with (hp | hm) | ht
    · exact ⟨Or.inl (Or.inl hp), fun h => (hdPre.2.2 _ hp _ h rfl).elim⟩
    · exact ⟨Or.inl (Or.inr hm.2), fun _ => hm.1⟩
    · exact ⟨Or.inr ht, fun h => (hdPost.2.2 _ (List.mem_append.mpr (Or.inr h)) _ ht rfl).elim⟩
  · intro h
    rcases h.1 with (hp | hm) | ht
    · exact Or.inl (Or.inl hp)
    · exact Or.inl (Or.inr ⟨h.2 hm,hm⟩)
    · exact Or.inr ht

theorem reserveCandidate_nodup (track : Bool) (pre mid post : List A)
    (hd : (pre ++ mid ++ post).Nodup) : (reserveCandidate track pre mid post).Nodup := by
  have hp := List.pairwise_append.mp (List.pairwise_append.mp hd).1
  have ht := List.pairwise_append.mp hd
  change List.Pairwise (fun a b => a ≠ b) (reserveCandidate track pre mid post)
  rw [reserveCandidate, List.pairwise_append, List.pairwise_append]
  refine ⟨⟨nodup_rungZig _ _ hp.1, ?_, ?_⟩,nodup_rungZig _ _ ht.2.1,?_⟩
  · rw [List.pairwise_map]
    exact hp.2.1.imp fun h he => h (congrArg Prod.snd he)
  · intro a ha b hb eq
    subst b
    exact hp.2.2 _ ((mem_rungZig _ _ _).mp ha) _ ((mem_straight _ _ _).mp hb).2 rfl
  · intro a ha b hb eq
    subst b
    apply ht.2.2 a.2 ?_ a.2 ((mem_rungZig _ _ _).mp hb) rfl
    rcases List.mem_append.mp ha with h | h
    · exact List.mem_append.mpr (Or.inl ((mem_rungZig _ _ _).mp h))
    · exact List.mem_append.mpr (Or.inr ((mem_straight _ _ _).mp h).2)

theorem reserveCandidate_first (track : Bool) (pre mid post : List A) :
    (reserveCandidate track pre mid post).head?.map Prod.snd = (pre ++ mid ++ post).head? := by
  cases pre <;> cases mid <;> cases post <;> simp [reserveCandidate, rungZig]

theorem reserveCandidate_last (track : Bool) (pre mid post : List A) :
    (reserveCandidate track pre mid post).getLast?.map Prod.snd =
      (pre ++ mid ++ post).getLast? := by
  cases pre <;> cases mid <;> cases post <;>
    simp [reserveCandidate, rungZig_last, List.getLast?_cons]

/-- Local reservation with complete vertex-by-vertex coverage and no duplicates. -/
theorem reserveCandidate_correct (reserve : A → Bool) (R : A → A → Prop)
    (desired : Bool) (pre mid post : List A)
    (adj : Adjacent R (pre ++ mid ++ post)) (hd : (pre ++ mid ++ post).Nodup)
    (hpre : ∀ y ∈ pre, reserve y = false)
    (hmid : ∀ y ∈ mid, reserve y = true)
    (hpost : ∀ y ∈ post, reserve y = false) :
    (reserveCandidate desired pre mid post).Nodup ∧
    Adjacent (ProductMove Ne R) (reserveCandidate desired pre mid post) ∧
    (∀ p, p ∈ reserveCandidate desired pre mid post ↔
      p.2 ∈ pre ++ mid ++ post ∧ (p.2 ∈ mid → p.1 = desired)) := by
  obtain ⟨l, hl, eq⟩ := traverse_contiguous_reservation
    reserve R desired pre mid post adj hpre hmid hpost
  change l = reserveCandidate desired pre mid post at eq
  exact ⟨reserveCandidate_nodup _ _ _ _ hd, eq ▸ hl, reserveCandidate_mem _ _ _ _ hd⟩

end ReserveCoverage


section SegmentAssembly

variable {A : Type u}

structure ReserveChunk (A : Type u) where
  input : List A
  output : List (Bool × A)
  rows : Bool
  saved : List A

/-- All checks needed to compose per-segment outputs. -/
def ReserveChunk.Good (B : ReserveChunk A)
    (isRow : A → Bool) (R : A → A → Prop) (chosen : Bool) : Prop :=
  B.input ≠ [] ∧ B.output.Nodup ∧ Adjacent (SegmentMove isRow R) B.output ∧
  (B.output.head?.map Prod.snd = B.input.head?) ∧
  (B.output.getLast?.map Prod.snd = B.input.getLast?) ∧
  (∀ y ∈ B.input, isRow y = B.rows) ∧
  (∀ p, p ∈ B.output ↔
    p.2 ∈ B.input ∧ (if B.rows then (p.2 ∈ B.saved → p.1 = chosen) else p.1 = false))

def singleChunk (l : List A) : ReserveChunk A :=
  ⟨l,l.map (fun x => (false,x)), false, []⟩

def rowChunk (chosen : Bool) (pre mid post : List A) : ReserveChunk A :=
  ⟨pre ++ mid ++ post, reserveCandidate chosen pre mid post, true, mid⟩

theorem singleChunk_good (l : List A) (isRow : A → Bool) (R : A → A → Prop)
    (chosen : Bool) (hne : l ≠ []) (hn : l.Nodup) (ha : Adjacent R l)
    (hrow : ∀ a ∈ l, isRow a = false) :
    (singleChunk l).Good isRow R chosen := by
  refine ⟨hne, ?_, ?_, ?_, ?_, hrow, ?_⟩
  · change List.Pairwise (fun a b => a ≠ b) (l.map (fun x => (false,x)))
    rw [List.pairwise_map]
    exact hn.imp fun h he => h (congrArg Prod.snd he)
  · exact adjacent_map (S := SegmentMove isRow R) (fun x => (false,x))
      (fun _ _ h => Or.inr ⟨h, fun _ _ => rfl⟩) l ha
  · simp [singleChunk, Option.map_map, Function.comp_def]
  · simp [singleChunk, Option.map_map, Function.comp_def]
  · intro p
    exact (mem_straight _ _ _).trans and_comm

theorem reservedChunk_good (isRow reserve : A → Bool) (R : A → A → Prop)
    (chosen : Bool) (pre mid post : List A) (hn : (pre ++ mid ++ post).Nodup)
    (hne : pre ++ mid ++ post ≠ []) (ha : Adjacent R (pre ++ mid ++ post))
    (hrow : ∀ a ∈ pre ++ mid ++ post, isRow a = true)
    (hpre : ∀ a ∈ pre, reserve a = false)
    (hmid : ∀ a ∈ mid, reserve a = true)
    (hpost : ∀ a ∈ post, reserve a = false) :
    (rowChunk chosen pre mid post).Good isRow R chosen := by
  obtain ⟨hd, hAdj, hm⟩ := reserveCandidate_correct reserve R chosen pre mid post ha hn hpre hmid hpost
  refine ⟨hne,hd,?_ ,
    reserveCandidate_first chosen pre mid post,
    reserveCandidate_last chosen pre mid post, hrow, hm⟩
  change Adjacent (SegmentMove isRow R) (reserveCandidate chosen pre mid post)
  rw [← List.map_id (reserveCandidate chosen pre mid post)]
  refine adjacent_map_mem (S := SegmentMove isRow R) id _ hAdj ?_
  intro p hp q hq h
  change SegmentMove isRow R p q
  cases h with
  | inl h =>
      exact Or.inl ⟨h.2, hrow _ ((hm _).mp hp).1, h.1⟩
  | inr h => exact Or.inr ⟨h.2, fun _ _ => h.1⟩

theorem head_input_cons (B : ReserveChunk A) (bs : List (ReserveChunk A))
    (hne : B.input ≠ []) :
    ((B :: bs).flatMap ReserveChunk.input).head? = B.input.head? := by
  rw [List.flatMap_cons, List.head?_append]
  cases hb : B.input with
  | nil => exact (hne hb).elim
  | cons x l => rfl

theorem head_output_cons (B : ReserveChunk A) (bs : List (ReserveChunk A))
    (isRow : A → Bool) (R : A → A → Prop) (chosen : Bool)
    (hb : B.Good isRow R chosen) :
    ((B :: bs).flatMap ReserveChunk.output).head? = B.output.head? := by
  rw [List.flatMap_cons, List.head?_append]
  cases ho : B.output with
  | nil =>
      have hm := hb.2.2.2.1
      rw [ho] at hm
      cases hi : B.input with
      | nil => exact (hb.1 hi).elim
      | cons x l => rw [hi] at hm; cases hm
  | cons x l => rfl

/-- The forward part of the reservation procedure. Different row/single
    types at block boundaries make each entrance track independent. -/
theorem assemble_forward (chunks : List (ReserveChunk A))
    (isRow : A → Bool) (R : A → A → Prop) (chosen : Bool)
    (goods : ∀ b ∈ chunks, b.Good isRow R chosen)
    (alt : Adjacent Ne (chunks.map ReserveChunk.rows))
    (orig : Adjacent R (chunks.flatMap ReserveChunk.input)) :
    Adjacent (SegmentMove isRow R) (chunks.flatMap ReserveChunk.output) := by
  induction chunks with
  | nil => trivial
  | cons b chunks ih =>
      have hb := goods b List.mem_cons_self
      cases chunks with
      | nil =>
          simpa [List.flatMap] using hb.2.2.1
      | cons c chunks =>
          have hc := goods c (List.mem_cons_of_mem _ List.mem_cons_self)
          rw [List.flatMap_cons] at orig ⊢
          have parts := adjacent_append_parts _ _ orig
          have ht : Adjacent (SegmentMove isRow R)
              ((c :: chunks).flatMap ReserveChunk.output) :=
            ih (fun a ha => goods a (List.mem_cons_of_mem _ ha)) alt.2 parts.2.1
          apply adjacent_append _ _ hb.2.2.1 ht
          intro p q hp hq
          have ap : b.input.getLast? = some p.2 := by
            rw [← hb.2.2.2.2.1, hp]
            rfl
          have aq : ((c :: chunks).flatMap ReserveChunk.input).head? = some q.2 := by
            rw [head_input_cons c chunks hc.1, ← hc.2.2.2.1]
            rw [← head_output_cons c chunks isRow R chosen hc, hq]
            rfl
          refine Or.inr ⟨parts.2.2 p.2 q.2 ap aq, ?_⟩
          intro hpR hqR
          have pm : p.2 ∈ b.input := List.mem_of_getLast? ap
          have qm : q.2 ∈ c.input := by
            rw [head_input_cons c chunks hc.1] at aq
            exact List.mem_reverse.mp (List.mem_of_getLast? (by simpa using aq))
          exact (alt.1 ((hpR.symm.trans (hb.2.2.2.2.2.1 _ pm)).symm.trans
            (hqR.symm.trans (hc.2.2.2.2.2.1 _ qm)))).elim

theorem forward_source (chunks : List (ReserveChunk A)) (isRow : A → Bool)
    (R : A → A → Prop) (chosen : Bool) (goods : ∀ b ∈ chunks, b.Good isRow R chosen)
    (p : Bool × A) (hp : p ∈ chunks.flatMap ReserveChunk.output) :
    p.2 ∈ chunks.flatMap ReserveChunk.input := by
  obtain ⟨b,hb,hmem⟩ := List.mem_flatMap.mp hp
  exact List.mem_flatMap.mpr ⟨b,hb,((goods b hb).2.2.2.2.2.2 p).mp hmem |>.1⟩

theorem forward_nodup (chunks : List (ReserveChunk A))
    (isRow : A → Bool) (R : A → A → Prop) (chosen : Bool)
    (goods : ∀ b ∈ chunks, b.Good isRow R chosen)
    (hu : (chunks.flatMap ReserveChunk.input).Nodup) :
    (chunks.flatMap ReserveChunk.output).Nodup := by
  induction chunks with
  | nil => simp
  | cons b chunks ih =>
      have hb := goods b List.mem_cons_self
      have ht : ∀ a ∈ chunks, a.Good isRow R chosen :=
        fun a ha => goods a (List.mem_cons_of_mem _ ha)
      rw [List.flatMap_cons, List.Nodup, List.pairwise_append] at hu ⊢
      refine ⟨hb.2.1, ih ht hu.2.1, ?_⟩
      intro p hp q hq he
      subst q
      exact hu.2.2 p.2 ((hb.2.2.2.2.2.2 p).mp hp).1 p.2
        (forward_source chunks isRow R chosen ht p hq) rfl

theorem source_chunk_unique (chunks : List (ReserveChunk A)) (y : A)
    (hu : (chunks.flatMap ReserveChunk.input).Nodup) :
    ∀ b ∈ chunks, ∀ c ∈ chunks, y ∈ b.input → y ∈ c.input → b = c := by
  induction chunks with
  | nil => simp
  | cons z chunks ih =>
      rw [List.flatMap_cons, List.Nodup, List.pairwise_append] at hu
      intro b hb c hc hby hcy
      rcases List.mem_cons.mp hb with eb | hb
      · rcases List.mem_cons.mp hc with ec | hc
        · exact eb.trans ec.symm
        · rw [eb] at hby
          exact (hu.2.2 y hby y (List.mem_flatMap.mpr ⟨c,hc,hcy⟩) rfl).elim
      · rcases List.mem_cons.mp hc with ec | hc
        · rw [ec] at hcy
          exact (hu.2.2 y hcy y (List.mem_flatMap.mpr ⟨b,hb,hby⟩) rfl).elim
        · exact ih hu.2.1 b hb c hc hby hcy

theorem forward_mem (chunks : List (ReserveChunk A)) (isRow : A → Bool)
    (R : A → A → Prop) (chosen : Bool) (goods : ∀ b ∈ chunks, b.Good isRow R chosen)
    (hu : (chunks.flatMap ReserveChunk.input).Nodup)
    (subset : ∀ b ∈ chunks, ∀ y ∈ b.saved, y ∈ b.input) (p : Bool × A) :
    p ∈ chunks.flatMap ReserveChunk.output ↔
    p.2 ∈ chunks.flatMap ReserveChunk.input ∧
      (if isRow p.2 then (p.2 ∈ chunks.flatMap ReserveChunk.saved → p.1 = chosen)
       else p.1 = false) := by
  constructor
  · intro h
    obtain ⟨b,hb,hm⟩ := List.mem_flatMap.mp h
    have hgood := goods b hb
    obtain ⟨inp,cond⟩ := (hgood.2.2.2.2.2.2 p).mp hm
    refine ⟨List.mem_flatMap.mpr ⟨b,hb,inp⟩,?_⟩
    rw [hgood.2.2.2.2.2.1 _ inp]
    cases br : b.rows
    · simpa [br] using cond
    · simp only [br, if_true, if_false, Bool.true_eq] at cond ⊢
      intro hs
      obtain ⟨c,hc,mem⟩ := List.mem_flatMap.mp hs
      have eq := source_chunk_unique chunks p.2 hu b hb c hc inp (subset c hc _ mem)
      exact cond (eq.symm ▸ mem)
  · intro h
    obtain ⟨b,hb,inp⟩ := List.mem_flatMap.mp h.1
    have cond := h.2
    have hgood := goods b hb
    rw [hgood.2.2.2.2.2.1 _ inp] at cond
    refine List.mem_flatMap.mpr ⟨b,hb,(hgood.2.2.2.2.2.2 p).mpr ⟨inp,?_⟩⟩
    cases br : b.rows
    · simpa [br] using cond
    · simp only [br,if_true,if_false,Bool.true_eq] at cond ⊢
      intro hs
      exact cond (List.mem_flatMap.mpr ⟨b,hb,hs⟩)


theorem forward_ends (chunks : List (ReserveChunk A))
    (isRow : A → Bool) (R : A → A → Prop) (chosen : Bool)
    (goods : ∀ b ∈ chunks, b.Good isRow R chosen) :
    ((chunks.flatMap ReserveChunk.output).head?.map Prod.snd =
      (chunks.flatMap ReserveChunk.input).head?) ∧
    ((chunks.flatMap ReserveChunk.output).getLast?.map Prod.snd =
      (chunks.flatMap ReserveChunk.input).getLast?) := by
  induction chunks with
  | nil => exact ⟨rfl,rfl⟩
  | cons b chunks ih =>
      have hb := goods b List.mem_cons_self
      have ⟨hfront,hback⟩ := ih (fun d hd => goods d (List.mem_cons_of_mem _ hd))
      simp only [List.flatMap_cons, List.head?_append, List.getLast?_append, Option.map_or',
        hb.2.2.2.1, hb.2.2.2.2.1, hfront, hback, and_self]

/-- The reservation proof with a supplied row route and checked segment
    decomposition. If the forward part has the desired first state, both
    prescribed endpoints are obtained. This does not construct reservations
    or prove that a compatible start exists in the general splice cases. -/
theorem reservation_splice
    (chunks : List (ReserveChunk A)) (isRow : A → Bool) (R : A → A → Prop)
    (chosen : Bool) (route : List A) (finish endpoint : A) (start : Bool × A)
    (goods : ∀ b ∈ chunks, b.Good isRow R chosen)
    (alt : Adjacent Ne (chunks.map ReserveChunk.rows))
    (orig : Adjacent R (chunks.flatMap ReserveChunk.input))
    (hu : (chunks.flatMap ReserveChunk.input).Nodup)
    (subset : ∀ b ∈ chunks, ∀ y ∈ b.saved, y ∈ b.input)
    (savedRows : ∀ x ∈ route, isRow x = true)
    (savedExact : ∀ x, x ∈ route ↔ x ∈ chunks.flatMap ReserveChunk.saved)
    (returnU : route.Nodup) (returnAdj : Adjacent R route)
    (origEnd : (chunks.flatMap ReserveChunk.input).getLast? = some finish)
    (returnStart : route.head? = some finish) (returnEnd : route.getLast? = some endpoint)
    (startChosen : (chunks.flatMap ReserveChunk.output).head? = some start) :
    ∃ l : List (Bool × A), l.Nodup ∧ Adjacent (SegmentMove isRow R) l ∧
      l.head? = some start ∧ l.getLast? = some (!chosen,endpoint) ∧
      ∀ p, p ∈ l ↔ p.2 ∈ chunks.flatMap ReserveChunk.input ∧
        (p.1 = true → isRow p.2 = true) := by
  let front := chunks.flatMap ReserveChunk.output
  let back := route.map (fun x => (!chosen,x))
  have forwardAdj := assemble_forward chunks isRow R chosen goods alt orig
  have returnEdges : Adjacent (SegmentMove isRow R) back :=
    adjacent_map (S := SegmentMove isRow R) (fun x => (!chosen,x))
      (fun _ _ h => Or.inr ⟨h, fun _ _ => rfl⟩) route returnAdj
  have hf : finish ∈ route := List.mem_reverse.mp (List.mem_of_getLast? (by simpa using returnStart))
  have hEnd : front.getLast? = some (chosen,finish) := by
    have f := (forward_ends chunks isRow R chosen goods).2
    rw [origEnd] at f
    change front.getLast?.map Prod.snd = some finish at f
    cases eq : front.getLast? with
    | none => rw [eq] at f; cases f
    | some p =>
        rw [eq] at f
        have h : p.2 = finish := Option.some.inj f
        have hm : p ∈ front := List.mem_of_getLast? eq
        have hp := (forward_mem chunks isRow R chosen goods hu subset p).mp hm
        have row : isRow p.2 = true := h.symm ▸ savedRows finish hf
        have hs : p.2 ∈ chunks.flatMap ReserveChunk.saved := h.symm ▸ (savedExact finish).mp hf
        have hc := hp.2
        rw [if_pos row] at hc
        exact congrArg some (Prod.ext (hc hs) h)
  have hdFront : front.Nodup := forward_nodup chunks isRow R chosen goods hu
  have hdBack : back.Nodup := by
    change List.Pairwise (fun a b => a ≠ b) (route.map (fun x => (!chosen,x)))
    rw [List.pairwise_map]
    exact returnU.imp fun h eq => h (congrArg Prod.snd eq)
  refine ⟨front ++ back, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.Nodup, List.pairwise_append]
    refine ⟨hdFront,hdBack,?_⟩
    intro p hp q hq eq
    subst q
    obtain ⟨hb,hm⟩ := (mem_straight _ _ _).mp hq
    have fc := ((forward_mem chunks isRow R chosen goods hu subset p).mp hp).2
    rw [if_pos (savedRows p.2 hm)] at fc
    have he := fc ((savedExact p.2).mp hm)
    have contra : chosen = !chosen := he.symm.trans hb
    cases chosen <;> contradiction
  · apply adjacent_append _ _ forwardAdj returnEdges
    intro p q hp hq
    rw [hEnd] at hp
    have eqP : (chosen,finish) = p := Option.some.inj hp
    change (route.map (fun x => (!chosen,x))).head? = some q at hq
    rw [List.head?_map, returnStart] at hq
    have eqQ : (!chosen,finish) = q := Option.some.inj hq
    subst p
    subst q
    exact Or.inl ⟨rfl,savedRows finish hf,by change chosen ≠ !chosen; cases chosen <;> decide⟩
  · simp [List.head?_append, front, startChosen]
  · simp [List.getLast?_append, back, returnEnd]
  · intro p
    rw [List.mem_append]
    change (p ∈ chunks.flatMap ReserveChunk.output ∨ p ∈ route.map (fun x => (!chosen,x))) ↔ _
    rw [forward_mem chunks isRow R chosen goods hu subset p, mem_straight]
    constructor
    · intro h
      rcases h with ⟨hm, hp⟩ | ⟨_,hr⟩
      · refine ⟨hm,?_⟩
        intro htrue
        cases eq : isRow p.2
        · simp [eq,htrue] at hp
        · rfl
      · obtain ⟨b,hb,hmem⟩ := List.mem_flatMap.mp ((savedExact p.2).mp hr)
        exact ⟨List.mem_flatMap.mpr ⟨b,hb,subset b hb _ hmem⟩, fun _ => savedRows _ hr⟩
    · intro h
      by_cases hr : p.2 ∈ route
      · by_cases track : p.1 = chosen
        · exact Or.inl ⟨h.1, by rw [if_pos (savedRows p.2 hr)]; exact fun _ => track⟩
        · exact Or.inr ⟨Bool.eq_not_of_ne track, hr⟩
      · apply Or.inl
        refine ⟨h.1,?_⟩
        by_cases hr' : isRow p.2 = true
        · rw [if_pos hr']
          exact fun hh => (hr ((savedExact p.2).mpr hh)).elim
        · rw [if_neg hr']
          cases eq : p.1
          · rfl
          · exact (hr' (h.2 eq)).elim


def freeRowChunk (startTrack : Bool) (l : List A) : ReserveChunk A :=
  ⟨l,rungZig startTrack l,true,[]⟩

theorem freeRowChunk_good (l : List A) (isRow : A → Bool) (R : A → A → Prop)
    (chosen startTrack : Bool) (hne : l ≠ []) (hn : l.Nodup) (ha : Adjacent R l)
    (hrow : ∀ a ∈ l, isRow a = true) :
    (freeRowChunk startTrack l).Good isRow R chosen := by
  refine ⟨hne,nodup_rungZig startTrack l hn, ?_, ?_, ?_, hrow,?_⟩
  · change Adjacent (SegmentMove isRow R) (rungZig startTrack l)
    rw [← List.map_id (rungZig startTrack l)]
    refine adjacent_map_mem (S := SegmentMove isRow R) id _
      (adjacent_rungZig R startTrack l ha) ?_
    intro p hp q hq h
    cases h with
    | inl h => exact Or.inl ⟨h.2, hrow _ ((mem_rungZig _ _ _).mp hp), h.1⟩
    | inr h => exact Or.inr ⟨h.2, fun _ _ => h.1⟩
  · cases l <;> rfl
  · simp [freeRowChunk,rungZig_last,Option.map_map,Function.comp_def]
  · intro p
    simpa [freeRowChunk] using mem_rungZig startTrack p l

/-- A compatible first original-track endpoint is automatic when the first
    chunk consists of single states or is an unreserved row segment. The
    remainder of the route and block certificates still have to be supplied. -/
theorem reservation_splice_start_if_first_free
    (l : List A) (first : ReserveChunk A) (chunks : List (ReserveChunk A))
    (isRow : A → Bool) (R : A → A → Prop)
    (route : List A) (finish endpoint start : A)
    (which : first = singleChunk l ∨ first = freeRowChunk false l)
    (startL : l.head? = some start)
    (goods : ∀ b ∈ first :: chunks, b.Good isRow R false)
    (alt : Adjacent Ne ((first :: chunks).map ReserveChunk.rows))
    (orig : Adjacent R ((first :: chunks).flatMap ReserveChunk.input))
    (hu : ((first :: chunks).flatMap ReserveChunk.input).Nodup)
    (subset : ∀ b ∈ first :: chunks, ∀ y ∈ b.saved, y ∈ b.input)
    (savedRows : ∀ x ∈ route, isRow x = true)
    (savedExact : ∀ x, x ∈ route ↔ x ∈ (first :: chunks).flatMap ReserveChunk.saved)
    (returnU : route.Nodup) (returnAdj : Adjacent R route)
    (origEnd : ((first :: chunks).flatMap ReserveChunk.input).getLast? = some finish)
    (returnStart : route.head? = some finish) (returnEnd : route.getLast? = some endpoint) :
    ∃ l : List (Bool × A), l.Nodup ∧ Adjacent (SegmentMove isRow R) l ∧
      l.head? = some (false,start) ∧ l.getLast? = some (true,endpoint) ∧
      ∀ p, p ∈ l ↔ p.2 ∈ (first :: chunks).flatMap ReserveChunk.input ∧
        (p.1 = true → isRow p.2 = true) := by
  have hb := goods first List.mem_cons_self
  apply reservation_splice (first :: chunks) isRow R false route finish endpoint
    (false,start) goods alt orig hu subset savedRows savedExact returnU returnAdj origEnd
    returnStart returnEnd
  rw [head_output_cons first chunks isRow R false hb]
  rcases which with eq | eq
  · rw [eq]
    simp [singleChunk,startL]
  · rw [eq]
    cases l with
    | nil => cases startL
    | cons a l =>
        have he : a = start := Option.some.inj startL
        subst a
        rfl


end SegmentAssembly


section AssemblyWithAux

variable [DecidableEq V] [DecidableEq E]

omit [DecidableEq E] in
theorem fromAux_valid_of_valid (x : {x : V // x ≠ r})
    (e : {e : E // G.head e = x.val}) (he : G.tail e.val = r)
    (z : V) (b : ParentMap (auxGraph G r z) x.val) (hb : Valid (auxGraph G r z) x.val b) :
    Valid G r (fromAux G r x e z b) := by
  have aux : Valid _ _ (toAux G r x.val z (fromAux G r x e z b)) := by
    rwa [to_from_aux]
  exact ((aux_valid_iff_branch G r x e he z _ (chosen_at_fromAux G r x e z b)).mp aux).1

omit [DecidableEq E] in
theorem fromAux_injective (x : {x : V // x ≠ r})
    (e : {e : E // G.head e = x.val}) (z : V)
    {a b : ParentMap (auxGraph G r z) x.val}
    (h : fromAux G r x e z a = fromAux G r x e z b) : a = b := by
  have hh := congrArg (toAux G r x.val z) h
  simpa only [to_from_aux] using hh

/-- The final nonempty-aux concatenation once the two legally oriented
    traversals and matching seam have been obtained. This separates the
    combinatorial splice obligation from the labelled-graph assembly. -/
theorem lists_all_of_compatible_splice
    (x : {x : V // x ≠ r}) (e f : {e : E // G.head e = x.val})
    (he : G.tail e.val = r) (hfe : f ≠ e)
    (path : List E) (start row : ParentMap G r) (ref : Extends G r start path)
    (base : List (ParentMap G r))
    (bc : ∀ a, a ∈ base ↔ Valid G r a ∧ a x ≠ e)
    (front : List (Bool × ParentMap G r))
    (fc : ∀ p, p ∈ front ↔ p.2 ∈ base ∧ (p.1 = true → rowFlag G r x f p.2 = true))
    (fd : front.Nodup) (fa : Adjacent (SegmentMove (rowFlag G r x f) (Exchange G r)) front)
    (fs : front.head? = some (false,start)) (fe : front.getLast? = some (true,row))
    (aux : List (ParentMap (auxGraph G r (G.tail f.val)) x.val))
    (ac : ∀ b, b ∈ aux ↔ Valid (auxGraph G r (G.tail f.val)) x.val b)
    (ad : aux.Nodup) (aa : Adjacent (Exchange (auxGraph G r (G.tail f.val)) x.val) aux)
    (auxStart : ParentMap (auxGraph G r (G.tail f.val)) x.val)
    (ah : aux.head? = some auxStart)
    (seam : Exchange G r (replace G r row x e)
      (fromAux G r x e (G.tail f.val) auxStart)) :
    ∃ l, ListsAll G r path l := by
  let z := G.tail f.val
  let L := front.map (origTrack G r x e)
  let T := aux.map (fromAux G r x e z)
  have ld : L.Nodup := by
    apply nodup_map_mem front _ fd
    intro p hp q hq h
    apply origTrack_inj_on_segment G r x f e base (fun a ha => ((bc a).mp ha).2) ?_ ?_ h
    · exact (mem_segmentLift _ _ _ _).mpr ((fc p).mp hp)
    · exact (mem_segmentLift _ _ _ _).mpr ((fc q).mp hq)
  have td : T.Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact ad.imp fun h eq => h (fromAux_injective G r x e z eq)
  have lAdj : Adjacent (Exchange G r) L := by
    apply adjacent_map_mem (origTrack G r x e) front fa
    intro p hp q hq h
    have hp := (fc p).mp hp
    have hq := (fc q).mp hq
    exact origTrack_move G r x f e p q hp.2 hq.2 ((bc p.2).mp hp.1).2 ((bc q.2).mp hq.1).2 h
  have tAdj : Adjacent (Exchange G r) T :=
    adjacent_map _ (fun a b h => fromAux_exchange G r x e z a b h) aux aa
  refine ⟨L ++ T, ?_, ?_, ?_, ?_⟩
  · rw [List.Nodup, List.pairwise_append]
    refine ⟨ld,td,?_⟩
    intro a ha b hb eq
    subst b
    obtain ⟨⟨bit,p⟩,hp,rfl⟩ := List.mem_map.mp ha
    obtain ⟨b,hb,hbEq⟩ := List.mem_map.mp hb
    have hbV := (ac b).mp hb
    obtain ⟨hpBase,hpTrack⟩ := (fc (bit,p)).mp hp
    have hpV := ((bc p).mp hpBase).1
    have hpNo := ((bc p).mp hpBase).2
    cases bit
    · exact hpNo ((congrFun hbEq x).symm.trans (chosen_at_fromAux G r x e z b))
    · have hpf : p x = f := (rowFlag_iff G r x f p).mp (hpTrack rfl)
      change fromAux G r x e z b = replace G r p x e at hbEq
      let q := replace G r p x e
      have hqV : Valid G r q := valid_replace_root G r p x e he hpV
      have hqE : q x = e := replace_at G r p x e
      have haV : Valid (auxGraph G r z) x.val (toAux G r x.val z q) := by
        change fromAux G r x e z b = q at hbEq
        rw [← hbEq,to_from_aux]
        exact hbV
      have hqF : replace G r q x f = p := by
        rw [← hpf]
        exact replace_restore G r p x e
      have hfV : Valid G r (replace G r q x f) := hqF.symm ▸ hpV
      exact (e_tree_row_iff_not_aux G r x e f he q hqV hqE).mp hfV haV
  · intro q
    constructor
    · intro h
      rcases List.mem_append.mp h with hm | hm
      · obtain ⟨⟨bit,p⟩,hp,rfl⟩ := List.mem_map.mp hm
        have hpV := ((bc p).mp ((fc (bit,p)).mp hp).1).1
        cases bit
        · exact hpV
        · exact valid_replace_root G r p x e he hpV
      · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
        exact fromAux_valid_of_valid G r x e he z b ((ac b).mp hb)
    · intro hq
      by_cases hex : q x = e
      · by_cases hAux : Valid (auxGraph G r z) x.val (toAux G r x.val z q)
        · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr
            ⟨toAux G r x.val z q,(ac _).mpr hAux,from_to_aux G r x e z q hex⟩))
        · have hfV := (e_tree_row_iff_not_aux G r x e f he q hq hex).mpr hAux
          let p := replace G r q x f
          have hpf : p x = f := replace_at G r q x f
          have hpBase : p ∈ base := (bc p).mpr ⟨hfV,fun h => hfe (hpf.symm.trans h)⟩
          apply List.mem_append.mpr
          apply Or.inl
          apply List.mem_map.mpr
          refine ⟨(true,p), (fc _).mpr ⟨hpBase,fun _ => (rowFlag_iff G r x f p).mpr hpf⟩,?_⟩
          change replace G r (replace G r q x f) x e = q
          rw [← hex]
          exact replace_restore G r q x f
      · apply List.mem_append.mpr
        apply Or.inl
        exact List.mem_map.mpr ⟨(false,q),(fc _).mpr ⟨(bc _).mpr ⟨hq,hex⟩,by simp⟩,rfl⟩
  · apply adjacent_append _ _ lAdj tAdj
    intro a b ha hb
    change (front.map (origTrack G r x e)).getLast? = some a at ha
    change (aux.map (fromAux G r x e z)).head? = some b at hb
    rw [List.getLast?_map, fe] at ha
    rw [List.head?_map, ah] at hb
    have second : fromAux G r x e z auxStart = b := Option.some.inj hb
    have first : replace G r row x e = a := Option.some.inj ha
    change fromAux G r x e (G.tail f.val) auxStart = b at second
    rw [← first, ← second]
    exact seam
  · have startL : L.head? = some start := by
      change (front.map (origTrack G r x e)).head? = some start
      rw [List.head?_map,fs]
      rfl
    have hs : (L ++ T).head? = some start := by
      rw [List.head?_append,startL]
      rfl
    cases hh : L ++ T with
    | nil => rw [hh] at hs; cases hs
    | cons a rest =>
        rw [hh] at hs
        have eq : a = start := Option.some.inj hs
        subst a
        exact ⟨start,rest,rfl,ref⟩

end AssemblyWithAux


section DeletedArcTransport

def deleteArcGraph (e : E) : Digraph V {f : E // f ≠ e} where
  tail := fun f => G.tail f.val
  head := fun f => G.head f.val

def forgetDelete (e : E) (a : ParentMap (deleteArcGraph G e) r) : ParentMap G r :=
  fun y => ⟨(a y).val.val, (a y).property⟩

def restrictDelete (e : E) (a : ParentMap G r)
    (avoids : ∀ y, (a y).val ≠ e) : ParentMap (deleteArcGraph G e) r :=
  fun y => ⟨⟨(a y).val, avoids y⟩,(a y).property⟩

theorem forget_avoids (e : E) (a : ParentMap (deleteArcGraph G e) r)
    (y : {x : V // x ≠ r}) : (forgetDelete G r e a y).val ≠ e := (a y).val.property

theorem restrict_forget (e : E) (a : ParentMap (deleteArcGraph G e) r) :
    restrictDelete G r e (forgetDelete G r e a) (forget_avoids G r e a) = a := by
  funext y
  apply Subtype.ext
  apply Subtype.ext
  rfl

theorem forget_restrict (e : E) (a : ParentMap G r) (avoids : ∀ y, (a y).val ≠ e) :
    forgetDelete G r e (restrictDelete G r e a avoids) = a := by
  funext y
  apply Subtype.ext
  rfl

variable [DecidableEq V]

theorem parent_forget_delete (e : E) (a : ParentMap (deleteArcGraph G e) r)
    (y : V) : parent G r (forgetDelete G r e a) y =
      parent (deleteArcGraph G e) r a y := by
  simp [parent,deleteArcGraph,forgetDelete]

theorem climb_forget_delete (e : E) (a : ParentMap (deleteArcGraph G e) r)
    (k : Nat) (y : V) : climb G r (forgetDelete G r e a) k y =
      climb (deleteArcGraph G e) r a k y := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
      simp only [climb, parent_forget_delete, ih]

theorem valid_forget_delete_iff (e : E) (a : ParentMap (deleteArcGraph G e) r) :
    Valid G r (forgetDelete G r e a) ↔ Valid (deleteArcGraph G e) r a := by
  simp only [Valid,climb_forget_delete]

omit [DecidableEq V] in
theorem exchange_forget_delete_iff (e : E) (a b : ParentMap (deleteArcGraph G e) r) :
    Exchange G r (forgetDelete G r e a) (forgetDelete G r e b) ↔
      Exchange (deleteArcGraph G e) r a b := by
  constructor
  · intro h
    obtain ⟨y,hy,hz⟩ := h
    exact ⟨y, fun eq => hy (congrArg (fun x : {f : E // f ≠ e} => x.val) eq),
      fun z hne => Subtype.ext (hz z hne)⟩
  · intro h
    obtain ⟨y,hy,hz⟩ := h
    exact ⟨y, fun eq => hy (Subtype.ext eq),
      fun z hne => congrArg (fun x : {f : E // f ≠ e} => x.val) (hz z hne)⟩

omit [DecidableEq V] in
theorem avoids_arc_iff_at_head (x : {x : V // x ≠ r}) (e : {e : E // G.head e = x.val})
    (a : ParentMap G r) : (∀ y, (a y).val ≠ e.val) ↔ a x ≠ e := by
  constructor
  · intro h eq
    exact h x (congrArg Subtype.val eq)
  · intro h y eq
    have hy : y = x := Subtype.ext
      ((a y).property.symm.trans ((congrArg G.head eq).trans e.property))
    subst y
    exact h (Subtype.ext eq)

end DeletedArcTransport


section SegmentInterval

variable {A : Type u}

/-- A nonempty contiguous interval, traversed in either direction. -/
def IntervalRoute (rows out : List A) : Prop :=
  ∃ l mid r, rows = l ++ mid ++ r ∧ (out = mid ∨ out = mid.reverse)

theorem adjacent_prefix {R : A → A → Prop} (pre rest : List A)
    (h : Adjacent R (pre ++ rest)) : Adjacent R pre :=
  (adjacent_append_parts pre rest h).1

theorem prefix_through (start finish : A) (l : List A) (found : finish ∈ start :: l) :
    ∃ p rest, (start :: l) = p ++ rest ∧ p.head? = some start ∧ p.getLast? = some finish := by
  induction l generalizing start with
  | nil =>
      have he : finish = start := List.mem_singleton.mp found
      subst finish
      exact ⟨[start],[],rfl,rfl,rfl⟩
  | cons a l ih =>
      rcases List.mem_cons.mp found with he | hm
      · subst finish
        exact ⟨[start],a::l,rfl,rfl,rfl⟩
      · obtain ⟨p,rest,he,hp,hl⟩ := ih a hm
        exact ⟨start::p,rest,congrArg (List.cons start) he,rfl,by
          cases p with
          | nil => cases hp
          | cons x xs => exact hl⟩

theorem interval_between (rows : List A) (a b : A) (ha : a ∈ rows) (hb : b ∈ rows) :
    ∃ l, IntervalRoute rows l ∧ l.head? = some a ∧ l.getLast? = some b := by
  induction rows with
  | nil => cases ha
  | cons y rows ih =>
      rcases List.mem_cons.mp ha with ea | hta
      · subst a
        obtain ⟨p, rest, eq, hf, hl⟩ := prefix_through y b rows hb
        exact ⟨p,⟨[],p,rest,eq,Or.inl rfl⟩,hf,hl⟩
      · rcases List.mem_cons.mp hb with eb | htb
        · subst b
          obtain ⟨p, rest, eq, hf, hl⟩ := prefix_through y a rows ha
          exact ⟨p.reverse,⟨[],p,rest,eq,Or.inr rfl⟩, by simpa using hl,by simpa using hf⟩
        · obtain ⟨p,⟨l,mid,r,eq,hp⟩,hf,hl⟩ := ih hta htb
          exact ⟨p,⟨y::l,mid,r,congrArg (List.cons y) eq,hp⟩,hf,hl⟩

theorem interval_mem {rows out : List A} (h : IntervalRoute rows out) {a : A}
    (hm : a ∈ out) : a ∈ rows := by
  obtain ⟨l,mid,r,eq,ho⟩ := h
  have hmid : a ∈ mid := by
    rcases ho with same | rev
    · rwa [same] at hm
    · rwa [rev,List.mem_reverse] at hm 
  rw [eq]
  exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hmid)))

theorem interval_nodup {rows out : List A} (h : IntervalRoute rows out)
    (hd : rows.Nodup) : out.Nodup := by
  obtain ⟨l,mid,r,eq,ho⟩ := h
  rw [eq, List.Nodup, List.pairwise_append, List.pairwise_append] at hd
  rcases ho with h | h
  · rw [h]
    exact hd.1.2.1
  · rw [h,List.Nodup,List.pairwise_reverse]
    exact hd.1.2.1.imp fun h => Ne.symm h

theorem interval_adjacent {R : A → A → Prop} (symm : ∀ a b, R a b → R b a)
    {rows out : List A} (h : IntervalRoute rows out) (adj : Adjacent R rows) :
    Adjacent R out := by
  obtain ⟨l,mid,r,eq,ho⟩ := h
  rw [eq] at adj
  have hmid := (adjacent_append_parts l mid (adjacent_append_parts (l ++ mid) r adj).1).2.1
  rcases ho with h | h
  · rw [h]
    exact hmid
  · rw [h]
    exact adjacent_reverse symm mid hmid

end SegmentInterval


section SegmentQuotient

variable {I : Type u} {A : Type v}

def QuotientEdge (rows : I → List A) (R : A → A → Prop) (i j : I) : Prop :=
  ∃ a ∈ rows i, ∃ b ∈ rows j, R a b

/-- Lift a supplied simple quotient path into the row graph. The row-route
    pieces are still recorded separately, preserving the consecutive-interval
    invariant required by the reservation splice. -/
theorem lift_quotient_path (rows : I → List A) (R : A → A → Prop)
    (symm : ∀ a b, R a b → R b a)
    (each : ∀ i, (rows i).Nodup ∧ Adjacent R (rows i))
    (dis : ∀ i j, i ≠ j → ∀ y ∈ rows i, y ∉ rows j)
    (ids : List I) (hids : ids.Nodup) (edges : Adjacent (QuotientEdge rows R) ids)
    (first last : I) (a b : A) (hf : ids.head? = some first) (hl : ids.getLast? = some last)
    (ha : a ∈ rows first) (hb : b ∈ rows last) :
    ∃ parts : List (I × List A),
      parts.map Prod.fst = ids ∧
      (∀ p ∈ parts, IntervalRoute (rows p.1) p.2) ∧
      (parts.flatMap Prod.snd).Nodup ∧ Adjacent R (parts.flatMap Prod.snd) ∧
      (parts.flatMap Prod.snd).head? = some a ∧ (parts.flatMap Prod.snd).getLast? = some b := by
  induction ids generalizing first a with
  | nil => cases hf
  | cons i ids ih =>
     have hi : i = first := Option.some.inj hf
     subst first
     cases ids with
     | nil =>
        have he : i = last := Option.some.inj hl
        subst last
        obtain ⟨p,hp,headP,lastP⟩ := interval_between (rows i) a b ha hb
        refine ⟨[(i,p)],rfl,?_,?_,?_,?_,?_⟩
        · intro q hq
          have eq := List.mem_singleton.mp hq
          subst q
          exact hp
        · simpa using interval_nodup hp (each i).1
        · simpa using interval_adjacent symm hp (each i).2
        · simpa using headP
        · simpa using lastP
     | cons j tail =>
        obtain ⟨u,hu,v,hv,edge⟩ := edges.1
        obtain ⟨p,hp,headP,lastP⟩ := interval_between (rows i) a u ha hu
        obtain ⟨parts,hparts,component,nodup,adj,headP2,lastP2⟩ :=
          ih (List.nodup_cons.mp hids).2 edges.2 j v rfl hl hv
        refine ⟨(i,p)::parts,?_ ,?_ ,?_ ,?_ ,?_ ,?_⟩
        · simp [hparts]
        · intro q hq
          rcases List.mem_cons.mp hq with eq | hh
          · subst q
            exact hp
          · exact component q hh
        · rw [List.flatMap_cons,List.Nodup,List.pairwise_append]
          refine ⟨interval_nodup hp (each i).1,nodup,?_⟩
          intro y hy z hz eq
          subst z
          obtain ⟨part,partM,inside⟩ := List.mem_flatMap.mp hz
          have partId : part.1 ∈ j :: tail := by
            rw [←hparts]
            exact List.mem_map.mpr ⟨part,partM,rfl⟩
          have neq : i ≠ part.1 := fun eq =>
            (List.nodup_cons.mp hids).1 (eq.symm ▸ partId)
          exact dis i part.1 neq y (interval_mem hp hy)
            (interval_mem (component part partM) inside)
        · rw [List.flatMap_cons]
          apply adjacent_append _ _ (interval_adjacent symm hp (each i).2) adj
          intro x y hx hy
          have ux : u = x := Option.some.inj (lastP.symm.trans hx)
          have vy : v = y := Option.some.inj (headP2.symm.trans hy)
          subst x
          subst y
          exact edge
        · simp [List.flatMap_cons, headP]
        · simp [List.flatMap_cons, lastP2]

end SegmentQuotient


section Connectivity

variable [DecidableEq V] [DecidableEq E]

noncomputable def validDepth (a : ParentMap G r) (ha : Valid G r a) (x : V) : Nat :=
  Classical.choose (depth_of_reach G r a ((valid_iff_reach G r a).mp ha x))

omit [DecidableEq E] in
theorem validDepth_depth (a : ParentMap G r) (ha : Valid G r a) (x : V) :
    Depth G r a x (validDepth G r a ha x) :=
  Classical.choose_spec (depth_of_reach G r a ((valid_iff_reach G r a).mp ha x))

omit [DecidableEq E] in
theorem validDepth_pred (a : ParentMap G r) (ha : Valid G r a) (x : {x : V // x ≠ r}) :
    validDepth G r a ha (G.tail (a x).val) + 1 = validDepth G r a ha x.val :=
  depth_unique G r a (.step x (validDepth_depth G r a ha _)) (validDepth_depth G r a ha _)

theorem least_nat_witness (P : Nat → Prop) (n : Nat) (h : P n) :
    ∃ k, P k ∧ ∀ j, P j → k ≤ j := by
  classical
  by_cases existsSmaller : ∃ k, k < n ∧ P k
  · obtain ⟨k,hlt,hk⟩ := existsSmaller
    exact least_nat_witness P k hk
  · refine ⟨n,h,?_⟩
    intro j hj
    by_cases hlt : j < n
    · exact (existsSmaller ⟨j,hlt,hj⟩).elim
    · omega
termination_by n

omit [DecidableEq E] in
theorem agree_ancestors_avoids (a b : ParentMap G r) (hb : Valid G r b)
    (cut : {x : V // x ≠ r})
    (agree : ∀ y : {x : V // x ≠ r}, validDepth G r b hb y.val < validDepth G r b hb cut.val →
      a y = b y)
    {v : V} {k : Nat} (d : Depth G r b v k) (lt : k < validDepth G r b hb cut.val) :
    Avoid G r a cut v := by
  induction d with
  | root => exact .root
  | @step y k d ih =>
      have eqDepth := depth_unique G r b (.step y d) (validDepth_depth G r b hb y.val)
      have agreeY := agree y (eqDepth ▸ lt)
      have ne : y ≠ cut := by
        intro eq
        subst y
        omega
      exact .step y ne (by simpa only [agreeY] using ih (by omega))

def diffMark (a b : ParentMap G r) (x : {x : V // x ≠ r}) : Bool :=
  decide (a x ≠ b x)

theorem split_point {A : Type u} (x : A) (l : List A) (hm : x ∈ l) :
    ∃ pre post, l = pre ++ x :: post := by
  induction l with
  | nil => cases hm
  | cons y l ih =>
      rcases List.mem_cons.mp hm with eq | h
      · subst y
        exact ⟨[],l,rfl⟩
      · obtain ⟨pre,post,he⟩ := ih h
        exact ⟨y::pre,post,congrArg (List.cons y) he⟩

theorem difference_count_replace (a b : ParentMap G r)
    (coords : List {x : V // x ≠ r}) (hd : coords.Nodup)
    (x : {x : V // x ≠ r}) (hx : x ∈ coords) (different : a x ≠ b x) :
    coords.countP (diffMark G r a b) =
      coords.countP (diffMark G r (replace G r a x (b x)) b) + 1 := by
  obtain ⟨l,t,eq⟩ := split_point x coords hx
  rw [eq] at hd ⊢
  have nodup := List.pairwise_append.mp hd
  have hNotL : x ∉ l := fun h => nodup.2.2 x h x List.mem_cons_self rfl
  have hNotT : x ∉ t := (List.nodup_cons.mp nodup.2.1).1
  have hcount (u : List {x : V // x ≠ r}) (hm : x ∉ u) :
      u.countP (diffMark G r a b) =
        u.countP (diffMark G r (replace G r a x (b x)) b) := by
    apply List.countP_congr
    intro y hy
    have hn : y ≠ x := fun h => hm (h ▸ hy)
    simp only [diffMark, replace_away G r a x (b x) y hn]
  have xc : diffMark G r a b x = true := by simp [diffMark,different]
  have xr : diffMark G r (replace G r a x (b x)) b x = false := by simp [diffMark]
  simp only [List.countP_append, List.countP_cons, xc, xr, if_true, if_false,
    Bool.true_eq, Bool.false_eq_true, hcount l hNotL, hcount t hNotT, Nat.add_zero]
  omega

/-- Reparent the shallowest disagreement in the target tree at each step.
    This is an exact Hamming-length exchange path in arbitrary directed
    multigraphs and never disturbs any common incoming arc. -/
theorem exchange_path_hamming
    (coords : List {x : V // x ≠ r}) (nodup : coords.Nodup)
    (complete : ∀ x, x ∈ coords)
    (a b : ParentMap G r) (ha : Valid G r a) (hb : Valid G r b) :
    ∃ l, l.head? = some a ∧ l.getLast? = some b ∧ Adjacent (Exchange G r) l ∧
      l.length = coords.countP (diffMark G r a b) + 1 ∧
      (∀ t ∈ l, Valid G r t ∧ ∀ x, t x = a x ∨ t x = b x) := by
  classical
  by_cases eq : a = b
  · subst b
    refine ⟨[a],rfl,rfl,trivial,?_,?_⟩
    · have h : coords.countP (diffMark G r a a) =
          coords.countP (fun _ => false) :=
        List.countP_congr (fun _ _ => by simp [diffMark])
      simp [h]
    · intro t ht
      have he := List.mem_singleton.mp ht
      subst t
      exact ⟨ha,fun _ => Or.inl rfl⟩
  · have d : ∃ x, a x ≠ b x := by
      apply Classical.byContradiction
      intro hn
      apply eq
      funext x
      exact Classical.byContradiction (fun h => hn ⟨x,h⟩)
    obtain ⟨x0,hx0⟩ := d
    let P : Nat → Prop := fun n => ∃ x, a x ≠ b x ∧ validDepth G r b hb x.val = n
    obtain ⟨k,⟨x,hx,hk⟩,least⟩ := least_nat_witness P (validDepth G r b hb x0.val)
      ⟨x0,hx0,rfl⟩
    have agreed : ∀ y : {x : V // x ≠ r},
        validDepth G r b hb y.val < validDepth G r b hb x.val → a y = b y := by
      intro y hy
      apply Classical.byContradiction
      intro h
      have hl := least (validDepth G r b hb y.val) ⟨y,h,rfl⟩
      omega
    let a' := replace G r a x (b x)
    have avoid : Avoid G r a x (G.tail (b x).val) :=
      agree_ancestors_avoids G r a b hb x agreed (validDepth_depth G r b hb _) (by
        have ht := validDepth_pred G r b hb x
        omega)
    have ha' : Valid G r a' := valid_replace_of_avoid G r a x (b x) ha avoid
    have decreased := difference_count_replace G r a b coords nodup x (complete x) hx
    obtain ⟨l,h1,h2,h3,h4,h5⟩ := exchange_path_hamming coords nodup complete a' b ha' hb
    have hstep : Exchange G r a a' := exchange_replace G r a x (b x)
      (fun he => hx (Subtype.ext he))
    refine ⟨a::l,rfl,?_,?_,?_,?_⟩
    · cases l with
      | nil => cases h1
      | cons p ps => exact h2
    · cases l with
      | nil => cases h1
      | cons p ps =>
          have he : p = a' := Option.some.inj h1
          subst p
          exact ⟨hstep,h3⟩
    · change l.length + 1 = _
      rw [h4, decreased]
    · intro t ht
      rcases List.mem_cons.mp ht with eq | hm
      · subst t
        exact ⟨ha,fun _ => Or.inl rfl⟩
      · refine ⟨(h5 t hm).1,?_⟩
        intro y
        rcases (h5 t hm).2 y with eq | eq
        · by_cases hxy : y = x
          · subst y
            exact Or.inr (eq.trans (replace_at G r a x (b x)))
          · exact Or.inl (eq.trans (replace_away G r a x (b x) y hxy))
        · exact Or.inr eq
termination_by coords.countP (diffMark G r a b)
decreasing_by
  change coords.countP (diffMark G r (replace G r a x (b x)) b) < _
  omega

end Connectivity


/-- The intended finite-graph general theorem statement, not asserted or proved
    here. Finite vertex and labelled arc types are explicit. -/
def GeneralKnuth : Prop :=
  ∀ (nv ne : Nat) (G : Digraph (Fin nv) (Fin ne)) (r : Fin nv) (path : List (Fin ne)),
    RootPath G r path →
    (∃ a : ParentMap G r, Valid G r a ∧ Extends G r a path) →
    ∃ l, ListsAll G r path l

end Knuth

#print axioms Knuth.valid_iff_reach
#print axioms Knuth.valid_of_rank
#print axioms Knuth.exchange_replace
#print axioms Knuth.reach_iff_arcReach
#print axioms Knuth.valid_replace_of_avoid
#print axioms Knuth.mem_snake
#print axioms Knuth.nodup_snake
#print axioms Knuth.adjacent_snake
#print axioms Knuth.finite_product_gray


#print axioms Knuth.dag_lists_all_from

#print axioms Knuth.depth_unique
#print axioms Knuth.valid_replace_iff_avoid

#print axioms Knuth.nodup_rungZig
#print axioms Knuth.adjacent_rungZig
#print axioms Knuth.rungZig_last

#print axioms Knuth.rowLift_valid
#print axioms Knuth.rowLift_injective
#print axioms Knuth.rowLift_exchange

#print axioms Knuth.mem_segmentLift
#print axioms Knuth.nodup_segmentLift
#print axioms Knuth.adjacent_segmentLift

#print axioms Knuth.origTrack_inj_on_segment
#print axioms Knuth.origTrack_move

#print axioms Knuth.noAux_lists_all

#print axioms Knuth.parallel_root_lists_all

#print axioms Knuth.bridge_iff_old_valid_and_branch

#print axioms Knuth.from_to_aux
#print axioms Knuth.to_from_aux
#print axioms Knuth.aux_valid_iff_branch

#print axioms Knuth.fromAux_exchange
#print axioms Knuth.toAux_exchange

#print axioms Knuth.noAuxGraph_lists_all

#print axioms Knuth.e_tree_row_iff_not_aux

#print axioms Knuth.reference_seam_repair

#print axioms Knuth.feasible_root_path

#print axioms Knuth.selected_root_path

#print axioms Knuth.first_entry
#print axioms Knuth.split_walk_at_head

#print axioms Knuth.simple_aux_no_old_root
#print axioms Knuth.chosen_lift_to_original

#print axioms Knuth.pinned_aux_path

#print axioms Knuth.seam_for_reference

#print axioms Knuth.seam_for_row_reference

#print axioms Knuth.traverse_contiguous_reservation

#print axioms Knuth.reserveCandidate_correct

#print axioms Knuth.assemble_forward

#print axioms Knuth.forward_mem
#print axioms Knuth.forward_nodup

#print axioms Knuth.reservation_splice

#print axioms Knuth.lists_all_of_compatible_splice

#print axioms Knuth.reservation_splice_start_if_first_free

#print axioms Knuth.valid_forget_delete_iff
#print axioms Knuth.exchange_forget_delete_iff

#print axioms Knuth.interval_between
#print axioms Knuth.interval_adjacent

#print axioms Knuth.lift_quotient_path

#print axioms Knuth.exchange_path_hamming
