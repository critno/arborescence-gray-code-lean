import RefEndpoint
import Heavy
set_option autoImplicit false
namespace Knuth.Circle
open Reference
variable {V E : Type} (G : Digraph V E) (r : V)
local notation "Head" => {y : V // y ≠ r}
local notation "Tree" => ParentMap G r


structure Ring (p : Tree) : Prop where
  inj : Injective G r p
  some : ∃ y, ¬ Below G r p r y
  all : ∀ y z, ¬ Below G r p r y → ¬ Below G r p r z → Below G r p y z
  path : ∀ i : Head, Below G r p r i.val → ∀ a b : {d : E // G.head d = i.val},
    a ≠ p i → b ≠ p i → a = b

def Entry (p : Tree) (i : Head) (d : {e : E // G.head e = i.val}) : Prop :=
  ¬ Below G r p r i.val ∧ Below G r p r (G.tail d.val)

def Gap (p t : Tree) : Prop :=
  ∃ i : Head, Entry G r p i (t i) ∧
    ∀ j : Head, ¬ Below G r p r j.val → j ≠ i → t j = p j

def Odd [DecidableEq E] (p t : Tree) : Prop :=
  ∃ xs : List Head, xs.Nodup ∧ (∀ i, i ∈ xs) ∧ ∃ k,
    xs.countP (diffMark G r p t) = k+k+1

def Goal [DecidableEq V] [DecidableEq E] (p : Tree) : Prop :=
  ∃ t, GrayFrom G r t ∧ Gap G r p t ∧ Odd G r p t

theorem entry_ne {p : Tree} {i : Head} {d : {e : E // G.head e = i.val}}
    (h : Entry G r p i d) : d ≠ p i := by
  intro eq
  apply h.1
  apply Below.step i
  rw [← eq]; exact h.2

theorem tail_outside {p : Tree} {i : Head} (h : ¬ Below G r p r i.val) :
    ¬ Below G r p r (G.tail (p i).val) := fun d => h (.step i d)

theorem outside_last {p : Tree} {i : Head} (h : ¬ Below G r p r i.val)
    {y : V} (w : Below G r p i.val y) : ¬ Below G r p r y := by
  induction w with
  | refl => exact h
  | step j _ ih => exact fun d => ih (strip_below G r j d j.property)

theorem reachable_gap {p t : Tree} (w : ∀ y, Reach G r t y)
    (ring : Ring G r p) : ∃ i : Head, Entry G r p i (t i) := by
  classical
  obtain ⟨y,ny⟩ := ring.some
  have path := w y
  induction path with
  | root => exact False.elim (ny .refl)
  | step i _ ih =>
    by_cases h : Below G r p r (G.tail (t i).val)
    · exact ⟨i,ny,h⟩
    · exact ih h

theorem through_gap {p t : Tree} (ring : Ring G r p) (j : Head) (nj : ¬Below G r p r j.val)
    (agree : ∀ i : Head, ¬Below G r p r i.val → i ≠ j → t i = p i)
    {y : V} (ny : ¬Below G r p r y) : Joint G r p t j.val y := by
  classical
  have h := ring.all _ _ nj ny
  induction h with
  | refl => exact .refl
  | step i _ ih =>
    by_cases q : i = j
    · subst i; exact .refl
    · exact .step i (agree i ny q) (ih (tail_outside G r ny))

theorem forward_any {p : Tree} (inj : Injective G r p)
    {x y z : V} (xy : Below G r p x y) (xz : Below G r p x z) :
    Below G r p y z ∨ Below G r p z y := by
  have first : ∀ a b, Below G r p a b →
      b = a ∨ ∃ i : Head, G.tail (p i).val = a ∧ Below G r p i.val b := by
    intro a b h
    have j : Joint G r p p a b := by
      induction h with
      | refl => exact .refl
      | step i _ ih => exact .step i rfl ih
    rcases joint_first G r j with e|⟨i,e,_,d⟩
    · exact Or.inl e
    · exact Or.inr ⟨i,e,joint_left G r d⟩
  have aux : ∀ a b, Below G r p a b → ∀ c, Below G r p a c →
      Below G r p b c ∨ Below G r p c b := by
    intro a b h
    induction h with
    | refl => exact fun _ d => Or.inl d
    | step i h ih =>
      intro c d
      rcases ih c d with yes|no
      · rcases first _ _ yes with e|⟨j,e,q⟩
        · exact Or.inr (by subst c; exact .step i .refl)
        · have eq := inj j i e
          subst j
          exact Or.inl q
      · exact Or.inr (.step i no)
  exact aux x y xy z xz

theorem last_on_ray (p : Tree) (inj : Injective G r p)
    (vs : List V) (cov : ∀ y, y ∈ vs) :
    ∃ v, Below G r p r v ∧ ∀ y, Below G r p r y → Below G r p y v := by
  classical
  have get : ∀ l : List V, ∃ v, Below G r p r v ∧
      ∀ y ∈ l, Below G r p r y → Below G r p y v := by
    intro l
    induction l with
    | nil => exact ⟨r,.refl,by simp⟩
    | cons y l ih =>
      obtain ⟨v,h,m⟩ := ih
      by_cases fy : Below G r p r y
      · rcases forward_any G r inj fy h with low|up
        · exact ⟨v,h,by
            intro z hz d
            rcases List.mem_cons.mp hz with eq | inL
            · subst z; exact low
            · exact m z inL d⟩
        · exact ⟨y,fy,by
            intro z hz d
            rcases List.mem_cons.mp hz with eq | inL
            · subst z; exact .refl
            · exact below_trans G r p (m _ inL d) up⟩
      · exact ⟨v,h,fun z hz d => m _ ((List.mem_cons.mp hz).resolve_left
          (fun e => fy (e ▸ d))) d⟩
  obtain ⟨v,h,m⟩ := get vs
  exact ⟨v,h,fun y => m y (cov y)⟩

theorem all_before_tail {p t : Tree} (inj : Injective G r p) (j : Head)
    (loop : Joint G r p t j.val (G.tail (p j).val)) {y : V}
    (way : Below G r p j.val y) : Joint G r p t y (G.tail (p j).val) := by
  induction way with
  | refl => exact loop
  | step h path ih =>
    rcases joint_first G r ih with eq | ⟨u,e,_,rest⟩
    · have eq' := inj j h eq
      subst h; exact loop
    · have eq' := inj u h e
      subst u; exact rest

variable [DecidableEq V]

theorem replace_path {p : Tree} {j : Head} {d : {e : E // G.head e = j.val}}
    (en : Entry G r p j d) {u y : V} (ny : Below G r p r y)
    (h : Below G r p u y) : Below G r (replace G r p j d) u y := by
  induction h with
  | refl => exact .refl
  | step i _ ih =>
    have ne : i ≠ j := by rintro rfl; exact en.1 ny
    exact .step i (by rw [replace_away _ _ _ _ _ _ ne]; exact ih (strip_below G r i ny i.property))

theorem full_tree {p : Tree} (ring : Ring G r p) (j : Head) (d : {e : E // G.head e = j.val})
    (en : Entry G r p j d) :
    Valid G r (replace G r p j d) ∧
      ∀ i : Head, ¬ Below G r p r i.val →
        Below G r (replace G r p j d) i.val (G.tail (p j).val) := by
  classical
  let t := replace G r p j d
  have agree : ∀ i : Head, ¬ Below G r p r i.val → i ≠ j → t i = p i :=
    fun i _ n => replace_away _ _ _ _ _ _ n
  have rooted : Below G r t r j.val :=
    .step j (by rw [show t j = d from replace_at _ _ _ _ _]
                exact replace_path G r en en.2 en.2)
  have valid : Valid G r t := by
    apply (valid_iff_reach G r t).mpr
    intro y
    by_cases h : Below G r p r y
    · exact below_reach G r t (replace_path G r en h h) .root
    · exact below_reach G r t (joint_right G r (through_gap G r ring j en.1 agree h))
        (below_reach G r t rooted .root)
  refine ⟨valid,?_⟩
  intro i ni
  have loop := through_gap G r ring j en.1 agree (tail_outside G r en.1)
  exact joint_right G r (all_before_tail G r ring.inj j loop (ring.all _ _ en.1 ni))

end Knuth.Circle
#print axioms Knuth.Circle.full_tree

