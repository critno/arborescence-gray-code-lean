import CutArms
import Forced
import Stitch

set_option autoImplicit false
namespace Knuth.Reference
variable {V E : Type} (G : Digraph V E) (r : V)
local notation "Head" => {y : V // y ≠ r}
local notation "Tree" => ParentMap G r

def Injective (p : Tree) : Prop :=
  ∀ i j, G.tail (p i).val = G.tail (p j).val → i = j

def Binary (p : Tree) : Prop :=
  ∀ i : Head, ∀ a b : {d : E // G.head d = i.val}, a ≠ p i → b ≠ p i → a = b

/-- A path using only arcs common to the reference and the tree. -/
inductive Joint (p t : Tree) (z : V) : V → Prop where
  | refl : Joint p t z z
  | step (i : Head) (eq : t i = p i) :
      Joint p t z (G.tail (p i).val) → Joint p t z i.val

/-- Local certificate for a global optimum: each missing reference arc
    closes a reference cycle whose *other* arcs are all selected. -/
def Faithful (p t : Tree) : Prop :=
  ∀ i, t i ≠ p i → Joint G r p t i.val (G.tail (p i).val)

/-- Reachability after deleting the strict ancestors of the marker. -/
inductive Lane (p : Tree) (s : V) : V → Prop where
  | start : Lane p s s
  | add (d : E) (legal : Below G r p (G.head d) s → G.head d = s) :
    Lane p s (G.tail d) → Lane p s (G.head d)

def Marked (p t : Tree) (s : V) : Prop :=
  ∀ y, Lane G r p s y → Below G r t s y

theorem lane_legal {p : Tree} {s y : V} (h : Lane G r p s y) :
    Below G r p y s → y = s := by
  cases h with
  | start => exact fun _ => rfl
  | add _ ok _ => exact ok

theorem end_root (t : Tree) {a : V} (d : Below G r t a r) : a = r := by
  rcases below_view G r t d with h | ⟨k, hk, _⟩
  · exact h.symm
  · exact False.elim (k.property hk)

theorem strip_below {p : Tree} {a : V} (i : Head) (h : Below G r p a i.val)
    (ne : i.val ≠ a) : Below G r p a (G.tail (p i).val) := by
  rcases (below_view G r p h).resolve_left ne with ⟨k, eq, d⟩
  have e : k = i := Subtype.ext eq
  subst k
  exact d

theorem joint_view {p t : Tree} {a b : V} (h : Joint G r p t a b) :
    b = a ∨ ∃ i : Head, i.val = b ∧ t i = p i ∧ Joint G r p t a (G.tail (p i).val) := by
  cases h with
  | refl => exact Or.inl rfl
  | step i e d => exact Or.inr ⟨i,rfl,e,d⟩

theorem joint_strip {p t : Tree} {a : V} (i : Head) (h : Joint G r p t a i.val)
    (ne : i.val ≠ a) : t i = p i ∧ Joint G r p t a (G.tail (p i).val) := by
  rcases (joint_view G r h).resolve_left ne with ⟨k, eq, same,d⟩
  have e : k = i := Subtype.ext eq
  subst k
  exact ⟨same,d⟩

theorem joint_trans {p t : Tree} {a b c : V} (h : Joint G r p t a b)
    (k : Joint G r p t b c) : Joint G r p t a c := by
  induction k with
  | refl => exact h
  | step i e _ ih => exact .step i e ih

theorem joint_left {p t : Tree} {a b : V} (h : Joint G r p t a b) :
    Below G r p a b := by
  induction h with
  | refl => exact .refl
  | step i _ _ ih => exact .step i ih

theorem joint_right {p t : Tree} {a b : V} (h : Joint G r p t a b) :
    Below G r t a b := by
  induction h with
  | refl => exact .refl
  | step i e _ ih => exact .step i (by rw [e]; exact ih)

theorem joint_first {p t : Tree} {a b : V} (h : Joint G r p t a b) :
    b = a ∨ ∃ i : Head, G.tail (p i).val = a ∧ t i = p i ∧ Joint G r p t i.val b := by
  induction h with
  | refl => exact Or.inl rfl
  | step i e h ih =>
    rcases ih with eq | ⟨j,eq,ej,d⟩
    · exact Or.inr ⟨i,eq,e,.refl⟩
    · exact Or.inr ⟨j,eq,ej,.step i e d⟩

theorem gap_disjoint {p t : Tree} {i j : Head} {y : V} (hi : t i ≠ p i)
    (hj : t j ≠ p j) (a : Joint G r p t i.val y) (b : Joint G r p t j.val y) : i = j := by
  classical
  induction a with
  | refl =>
    by_cases e : i = j
    · exact e
    · exact False.elim (hi (joint_strip G r i b (fun q => e (Subtype.ext q))).1)
  | step k e _ ih =>
    have ne : k.val ≠ j.val := by
      intro eq
      have h : k = j := Subtype.ext eq
      subst k
      exact hj e
    exact ih (joint_strip G r k b ne).2

/-- A reference gap's entire forward orbit, all the way to the return
    arc, stays on its certificate. No global component decomposition. -/
theorem gap_forward {p t : Tree} (inj : Injective G r p)
    (ok : Faithful G r p t) (i : Head) (hi : t i ≠ p i)
    {y : V} (path : Below G r p i.val y) :
    Joint G r p t i.val y ∧ Joint G r p t y (G.tail (p i).val) := by
  induction path with
  | refl => exact ⟨.refl,ok i hi⟩
  | step k _ ih =>
    rcases joint_first G r ih.2 with e | ⟨j,e,same,rest⟩
    · have eq : i = k := inj i k e
      subst k
      exact ⟨.refl,ok i hi⟩
    · have eq : j = k := inj j k e
      subst j
      exact ⟨.step k same ih.1,rest⟩

theorem reach_below (t : Tree) {y : V} (d : Reach G r t y) :
    Below G r t r y := by
  induction d with
  | root => exact .refl
  | step i _ ih => exact .step i ih

theorem below_reach (t : Tree) {a y : V} (d : Below G r t a y)
    (start : Reach G r t a) : Reach G r t y := by
  induction d with
  | refl => exact start
  | step i _ ih => exact .step i ih

theorem gap_unreachable {p : Tree} (i : Head)
    (loop : Below G r p i.val (G.tail (p i).val)) {z : V}
    (outgoing : Below G r p i.val z) (reach : Reach G r p z) : False := by
  classical
  induction reach with
  | root => exact i.property (end_root G r p outgoing)
  | step k _ ih =>
    by_cases e : k = i
    · subst k
      exact ih loop
    · exact ih (strip_below G r k outgoing (fun q => e (Subtype.ext q)))

theorem faithful_on_root {p t : Tree} (ok : Faithful G r p t)
    {y : V} (root : Below G r p r y) : Joint G r p t r y := by
  classical
  induction root with
  | refl => exact .refl
  | step i d ih =>
    have same : t i = p i := by
      apply Classical.byContradiction
      intro ne
      have loop := joint_left G r (ok i ne)
      exact gap_unreachable G r i loop .refl (.step i (below_reach G r p d .root))
    exact .step i same ih

variable [DecidableEq V]

theorem valid_below (t : Tree) (ok : Valid G r t) (y : V) :
    Below G r t r y := reach_below G r t ((valid_iff_reach G r t).mp ok y)

theorem gray_valid {t : Tree} (gray : GrayFrom G r t) : Valid G r t := by
  obtain ⟨l,_,c,_,e⟩ := gray
  exact (c t).mp (List.mem_of_mem_head? (show t ∈ l.head? from e))

theorem suffix_trivial {p t : Tree} (ok : Valid G r t) : Marked G r p t r :=
  fun y _ => valid_below G r t ok y

theorem last_gap {p t : Tree} (ok : Valid G r t) (y : V) :
    Joint G r p t r y ∨ ∃ i : Head, t i ≠ p i ∧ Joint G r p t i.val y := by
  classical
  have path := valid_below G r t ok y
  induction path with
  | refl => exact Or.inl .refl
  | step i _ ih =>
    by_cases h : t i = p i
    · rcases ih with d | ⟨j,e,d⟩
      · rw [h] at d
        exact Or.inl (.step i h d)
      · rw [h] at d
        exact Or.inr ⟨j,e,.step i h d⟩
    · exact Or.inr ⟨i,h,.refl⟩

end Knuth.Reference
#print axioms Knuth.Reference.gap_forward
#print axioms Knuth.Reference.last_gap

