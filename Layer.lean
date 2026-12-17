import ChainOrder
set_option autoImplicit false
namespace Knuth
variable {V E : Type} (G : Digraph V E) (r : V) [DecidableEq V] [DecidableEq E]
local notation "Tree" => ParentMap G r
local notation "Head" => {y : V // y ≠ r}


/-- Levels collapse any frozen branches to their attachment positions.
    On the movable spine itself, default arcs increase level by one. -/
structure Layer (U : Tree) (I : List Head) (level : V → Nat) : Prop where
  valid : Valid G r U
  root : level r = 0
  distinct : ∀ i ∈ I, ∀ j ∈ I, level i.val = level j.val → i = j
  down : ∀ i ∈ I, level (G.tail (U i).val) + 1 = level i.val
  flat : ∀ i, i ∉ I → level (G.tail (U i).val) = level i.val

def TurnRule (U : Tree) (level : V → Nat) (a : Tree) : Prop :=
  ∀ i, a i ≠ U i → G.tail (a i).val ≠ r →
    ∃ j, level i.val < level j.val ∧ level j.val ≤ level (G.tail (a i).val) ∧ a j ≠ U j

def NoShortcut (U : Tree) (I : List Head) (level : V → Nat) : Prop :=
  ∀ i ∈ I, ∀ d : {e : E // G.head e = i.val}, d ≠ U i → G.tail d.val ≠ r →
    level i.val ≤ level (G.tail d.val)

def On (U : Tree) (I : List Head) (a : Tree) : Prop := ∀ i, a i ≠ U i → i ∈ I

omit [DecidableEq V] [DecidableEq E] in
theorem finite_cap {A : Type} (f : A → Nat) (I : List A) :
    ∃ n : Nat, ∀ i ∈ I, f i ≤ n := by
  induction I with
  | nil => exact ⟨0,by simp⟩
  | cons i I ih =>
    obtain ⟨n,h⟩ := ih
    refine ⟨f i + n,?_⟩
    intro j m
    rcases List.mem_cons.mp m with e|m
    · subst j;omega
    have := h j m
    omega

end Knuth
namespace Knuth.Layer
variable {V E : Type} {G : Digraph V E} {r : V} [DecidableEq V]
local notation "Tree" => ParentMap G r
local notation "Head" => {y : V // y ≠ r}
variable {U : ParentMap G r} {I : List {v : V // v ≠ r}} {level : V → Nat}
variable (L : Layer G r U I level)
include L

theorem positive {i : Head} (hi : i ∈ I) : 0 < level i.val := by
  have := L.down i hi
  omega

theorem low_avoid {i : Head} {v : V}
    (low : level v < level i.val) : Avoid G r U i v := by
  have h := (valid_iff_reach G r U).mp L.valid v
  induction h with
  | root => exact .root
  | step k _ ih =>
    have ki : k ≠ i := by intro e;subst k;omega
    refine .step k ki (ih ?_)
    by_cases m : k ∈ I
    · have := L.down k m
      omega
    rw [L.flat k m]
    exact low

theorem parent_level {i k : Head} (hi : i ∈ I) (ki : k ≠ i)
    (h : level i.val ≤ level k.val) :
    level i.val ≤ level (G.tail (U k).val) ∧ level (G.tail (U k).val) ≤ level k.val := by
  by_cases m : k ∈ I
  · have ne : level k.val ≠ level i.val := fun e => ki (L.distinct k m i hi e)
    have := L.down k m
    omega
  · rw [L.flat k m]
    exact ⟨h,Nat.le_refl _⟩

/-- Following a legal route to a level at least i without using i must
    reveal a strictly later active head on that interval. -/
theorem active_on_avoid (a : Tree) (onsp : On G r U I a)
    (i : Head) (hi : i ∈ I) {v : V} (av : Avoid G r a i v)
    (h : level i.val ≤ level v) :
    ∃ j, level i.val < level j.val ∧ level j.val ≤ level v ∧ a j ≠ U j := by
  induction av with
  | root =>
    have := L.positive hi
    rw [L.root] at h
    omega
  | step k ki _ ih =>
    by_cases eq : a k = U k
    · have t := L.parent_level hi ki h
      rw [eq] at ih
      obtain ⟨j,ij,jp,ne⟩ := ih t.1
      exact ⟨j,ij,Nat.le_trans jp t.2,ne⟩
    · have ne : level k.val ≠ level i.val := fun e => ki (L.distinct k (onsp k eq) i hi e)
      exact ⟨k,by omega,Nat.le_refl _,eq⟩

theorem necessary (back : NoShortcut G r U I level)
    (a : Tree) (onsp : On G r U I a) (ha : Valid G r a) : TurnRule G r U level a := by
  intro i ne nr
  have hi := onsp i ne
  have rw0 : replace G r a i (a i) = a := by
    funext j
    by_cases ji : j = i
    · subst j;exact replace_at G r _ _ _
    exact replace_away G r _ _ _ j ji
  have av := (valid_replace_iff_avoid G r a i (a i) ha).mp (by rw [rw0];exact ha)
  exact L.active_on_avoid a onsp i hi av (back i hi (a i) ne nr)

/-- A later active head j acts as a barrier: every default predecessor
    chain started at level >= j reaches some active head at level >= j. -/
theorem from_active (a : Tree) (onsp : On G r U I a)
    (j : Head) (jn : a j ≠ U j)
    (good : ∀ h, a h ≠ U h → level j.val ≤ level h.val → Reach G r a h.val)
    {v : V} (jv : level j.val ≤ level v) : Reach G r a v := by
  have hv := (valid_iff_reach G r U).mp L.valid v
  induction hv with
  | root => exact .root
  | step k _ ih =>
    by_cases eq : a k = U k
    · have kj : k ≠ j := by intro e;subst k;exact jn eq
      exact .step k (by rw [eq];exact ih (L.parent_level (onsp j jn) kj jv).1)
    exact good k eq jv

theorem sufficient (a : Tree) (onsp : On G r U I a)
    (rule : TurnRule G r U level a) : Valid G r a := by
  obtain ⟨cap,bd⟩ := finite_cap (fun i : Head => level i.val) I
  have go : ∀ n, ∀ i, a i ≠ U i → cap ≤ n + level i.val → Reach G r a i.val := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro i ne sz
      apply Reach.step i
      by_cases eq : G.tail (a i).val = r
      · rw [eq]; exact .root
      obtain ⟨j,ij,jt,jn⟩ := rule i ne eq
      apply L.from_active a onsp j jn _ jt
      intro k kn jk
      have upper : level k.val ≤ cap := bd k (onsp k kn)
      exact ih (cap - level k.val) (by omega) k kn (by omega)
  apply (valid_iff_reach G r _).mpr
  intro v
  have hv := (valid_iff_reach G r U).mp L.valid v
  induction hv with
  | root => exact .root
  | step k _ ih =>
    by_cases eq : a k = U k
    · exact .step k (by rw [eq];exact ih)
    exact go cap k eq (by omega)

theorem chain_characterization (back : NoShortcut G r U I level)
    (a : Tree) (onsp : On G r U I a) :
    Valid G r a ↔ TurnRule G r U level a :=
  ⟨L.necessary back a onsp,L.sufficient a onsp⟩

end Knuth.Layer
#print axioms Knuth.Layer.chain_characterization

namespace Knuth
variable {V E : Type} {G : Digraph V E} {r : V} [DecidableEq V]
local notation "Tree" => ParentMap G r
local notation "Head" => {y : V // y ≠ r}

def graft (U : Tree) (I : List Head) (a : Tree) : Tree :=
  fun i => if i ∈ I then a i else U i

theorem graft_on (U : Tree) (I : List Head) (a : Tree) : On G r U I (graft U I a) := by
  intro i ne
  by_cases m : i ∈ I
  · exact m
  · exact False.elim (ne (by simp [graft,m]))

theorem graft_back (U X : Tree) (I : List Head) (a : Tree) (h : On G r U I a) :
    graft U I (graft X I a) = a := by
  funext i
  by_cases m : i ∈ I
  · simp [graft,m]
  have eq : a i = U i := Classical.byContradiction (fun ne => m (h i ne))
  simp [graft,m,eq]

theorem graft_flip (X U : Tree) (I : List Head) (a b : Tree)
    (ha : On G r X I a) (hb : On G r X I b) (ex : Exchange G r a b) :
    Exchange G r (graft U I a) (graft U I b) := by
  obtain ⟨i,ne,same⟩ := ex
  have hi : i ∈ I := by
    apply Classical.byContradiction
    intro no
    have ea : a i = X i := Classical.byContradiction (fun h => no (ha i h))
    have eb : b i = X i := Classical.byContradiction (fun h => no (hb i h))
    exact ne (congrArg Subtype.val (ea.trans eb.symm))
  refine ⟨i,by simpa only [graft,if_pos hi],?_⟩
  intro j ji
  by_cases m : j ∈ I
  · simpa only [graft,if_pos m] using same j ji
  · simp [graft,m]

def IsModel (K : SpineBook G r) (U : Tree) (I : List Head) (level : V → Nat) : Prop :=
  (∀ i ∈ I, K.base i = U i) ∧ (∀ i ∈ I, K.rank i = level i.val) ∧
  ∀ i ∈ I, ∀ d : {e : E // G.head e = i.val},
    K.thresh i d = (if G.tail d.val = r then none else some (level (G.tail d.val)))

theorem model_iff (K : SpineBook G r) (U : Tree) (I : List Head) (level : V → Nat)
    (lay : Layer G r U I level) (back : NoShortcut G r U I level)
    (model : IsModel K U I level) (a : Tree) :
    K.Legal I a ↔ On G r K.base I a ∧ Valid G r (graft U I a) := by
  obtain ⟨same,rk,th⟩ := model
  have onG := graft_on U I a
  have equiv : ∀ i ∈ I, (graft U I a i ≠ U i ↔ a i ≠ K.base i) :=
    fun i hi => by simp only [graft,if_pos hi,same i hi]
  rw [lay.chain_characterization back _ onG]
  constructor
  · intro h
    refine ⟨fun i ne => (h i ne).1,?_⟩
    intro i ne nr
    have hi := onG i ne
    have hi0 := (equiv i hi).mp ne
    simp only [graft,if_pos hi] at nr ⊢
    obtain ⟨j,ij,jt,jn⟩ := (h i hi0).2 (level (G.tail (a i).val))
      (by rw [th i hi,if_neg nr])
    have hj := (h j jn).1
    rw [rk i hi,rk j hj] at ij
    rw [rk j hj] at jt
    exact ⟨j,ij,jt,(equiv j hj).mpr jn⟩
  · rintro ⟨onA,rule⟩ i ne
    have hi := onA i ne
    refine ⟨hi,?_⟩
    intro h eq
    rw [th i hi] at eq
    by_cases nr : G.tail (a i).val = r
    · rw [if_pos nr] at eq; contradiction
    rw [if_neg nr] at eq
    obtain rfl := Option.some.inj eq
    obtain ⟨j,ij,jt,jn⟩ := rule i ((equiv i hi).mpr ne) (by simpa only [graft,if_pos hi])
    have hj := onG j jn
    refine ⟨j,by rw [rk i hi,rk j hj];exact ij,?_,(equiv j hj).mp jn⟩
    simpa only [graft,if_pos hi,rk j hj] using jt

end Knuth
#print axioms Knuth.model_iff

