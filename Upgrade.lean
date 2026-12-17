import Layer
set_option autoImplicit false
namespace Knuth.SpineBook
variable {V E : Type} {G : Digraph V E} {r : V} [DecidableEq V]
local notation "Tree" => ParentMap G r
local notation "Head" => {y : V // y ≠ r}
variable (K : SpineBook G r)


def raised (mark : E → Bool) (t : Nat) : SpineBook G r :=
  { K with thresh := fun i g => if mark g.val then some t else K.thresh i g }

def Eligible (I : List Head) (s : Nat) (mark : E → Bool) : Prop :=
  ∀ i ∈ I, ∀ g : {d : E // G.head d = i.val}, mark g.val = true →
    K.rank i ≤ s ∧ K.thresh i g = some s

def Later (a : Tree) (i : Head) (h : Nat) : Prop :=
  ∃ j, K.rank i < K.rank j ∧ K.rank j ≤ h ∧ a j ≠ K.base j

def Fault (a : Tree) (i : Head) : Prop :=
  a i ≠ K.base i ∧ ∃ h, K.thresh i (a i) = some h ∧ ¬K.Later a i h

omit [DecidableEq V] in
theorem illegal_fault {I : List Head} {a : Tree}
    (onsp : On G r K.base I a) (ill : ¬K.Legal I a) : ∃ i, K.Fault a i := by
  classical
  apply Classical.byContradiction
  intro none
  apply ill
  intro i ne
  exact ⟨onsp i ne,fun h hh => Classical.byContradiction (fun nl => none ⟨i,ne,h,hh,nl⟩)⟩

omit [DecidableEq V] in
theorem upgrade {I : List Head} {m m' : E → Bool} {s t : Nat}
    (ok : K.Eligible I s m') (st : s ≤ t)
    (sub : ∀ d, m d = true → m' d = true) {a : Tree}
    (ha : (K.raised m t).Legal I a) : (K.raised m' t).Legal I a := by
  intro i ne
  obtain ⟨mi,v⟩ := ha i ne
  refine ⟨mi,?_⟩
  intro h ht
  change (if m' (a i).val then some t else K.thresh i (a i)) = some h at ht
  by_cases old : m (a i).val = true
  · exact v h (by simpa only [raised,if_pos (sub _ old),if_pos old] using ht)
  by_cases new : m' (a i).val = true
  · rw [if_pos new] at ht
    obtain rfl := Option.some.inj ht
    obtain ⟨j,ij,js,jn⟩ := v s (by simpa only [raised,if_neg old] using (ok i mi (a i) new).2)
    exact ⟨j,ij,Nat.le_trans js st,jn⟩
  exact v h (by simpa only [raised,if_neg old,if_neg new] using ht)

omit [DecidableEq V] in
theorem baseline {I : List Head} {m : E → Bool} {s t : Nat}
    (ok : K.Eligible I s m) (st : s ≤ t) {a : Tree}
    (ha : K.Legal I a) : (K.raised m t).Legal I a :=
  K.upgrade (m := fun _ => false) ok st (fun _ h => False.elim (by contradiction)) ha

omit [DecidableEq V] in
theorem fault_description {I : List Head} {m : E → Bool} {s t : Nat}
    (ok : K.Eligible I s m) {a : Tree}
    (ha : (K.raised m t).Legal I a) {i : Head} (bad : K.Fault a i) :
    m (a i).val = true ∧ K.rank i ≤ s ∧ ¬K.Later a i s ∧ K.Later a i t := by
  obtain ⟨ne,h,eq,no⟩ := bad
  obtain ⟨mem,v⟩ := ha i ne
  have marked : m (a i).val = true := by
    apply Classical.byContradiction
    intro noMark
    exact no (v h (by simpa only [raised,if_neg noMark]))
  obtain ⟨le,eqs⟩ := ok i mem (a i) marked
  have hs := Option.some.inj (eq.symm.trans eqs)
  subst h
  exact ⟨marked,le,no,v t (by simp [raised,marked])⟩

omit [DecidableEq V] in
theorem fault_unique {I : List Head} {m : E → Bool} {s t : Nat}
    (ok : K.Eligible I s m) (inj : ∀ i ∈ I, ∀ j ∈ I, K.rank i = K.rank j → i = j)
    {a : Tree} (ha : (K.raised m t).Legal I a) {i j : Head}
    (bi : K.Fault a i) (bj : K.Fault a j) : i = j := by
  have di := K.fault_description ok ha bi
  have dj := K.fault_description ok ha bj
  have ni : ¬K.rank i < K.rank j := fun ij => di.2.2.1 ⟨j,ij,dj.2.1,bj.1⟩
  have nj : ¬K.rank j < K.rank i := fun ji => dj.2.2.1 ⟨i,ji,di.2.1,bi.1⟩
  exact inj i (ha i bi.1).1 j (ha j bj.1).1 (by omega)

omit [DecidableEq V] in
theorem transfer_fault {I : List Head} {m m' : E → Bool} {s t : Nat}
    (ok : K.Eligible I s m) (ok' : K.Eligible I s m') (st : s ≤ t)
    (inj : ∀ i ∈ I, ∀ j ∈ I, K.rank i = K.rank j → i = j)
    {a : Tree} (ha : (K.raised m t).Legal I a)
    {i : Head} (bi : K.Fault a i) (mark : m' (a i).val = true) :
    (K.raised m' t).Legal I a := by
  intro j ne
  have jm := (ha j ne).1
  refine ⟨jm,?_⟩
  intro h ht
  change (if m' (a j).val then some t else K.thresh j (a j)) = some h at ht
  by_cases e : j = i
  · subst j
    rw [if_pos mark] at ht
    obtain rfl := Option.some.inj ht
    exact (K.fault_description ok ha bi).2.2.2
  have notbad : ∀ h, K.thresh j (a j) = some h → K.Later a j h := by
    intro u eq
    exact Classical.byContradiction fun nl => e (K.fault_unique ok inj ha ⟨ne,u,eq,nl⟩ bi)
  by_cases h' : m' (a j).val = true
  · rw [if_pos h'] at ht
    obtain rfl := Option.some.inj ht
    obtain ⟨k,jk,ks,kn⟩ := notbad s (ok' j jm _ h').2
    exact ⟨k,jk,Nat.le_trans ks st,kn⟩
  rw [if_neg h'] at ht
  exact notbad _ ht

omit [DecidableEq V] in
theorem eligible_union {I : List Head} {m m' : E → Bool} {s : Nat}
    (ok : K.Eligible I s m) (ok' : K.Eligible I s m') :
    K.Eligible I s (fun d => m d || m' d) := by
  intro i mi g tag
  exact (Bool.or_eq_true_iff.mp tag).elim (ok i mi g) (ok' i mi g)

omit [DecidableEq V] in
theorem union_law {I : List Head} {m m' : E → Bool} {s t : Nat}
    (ok : K.Eligible I s m) (ok' : K.Eligible I s m') (st : s ≤ t)
    (inj : ∀ i ∈ I, ∀ j ∈ I, K.rank i = K.rank j → i = j) (a : Tree) :
    (K.raised (fun d => m d || m' d) t).Legal I a ↔
      (K.raised m t).Legal I a ∨ (K.raised m' t).Legal I a := by
  have un := K.eligible_union ok ok'
  constructor
  · intro ha
    by_cases base : K.Legal I a
    · exact Or.inl (K.baseline ok st base)
    obtain ⟨i,bad⟩ := K.illegal_fault (I := I) (fun j ne => (ha j ne).1) base
    have tag := (K.fault_description un ha bad).1
    exact (Bool.or_eq_true_iff.mp tag).imp (K.transfer_fault un ok st inj ha bad)
      (K.transfer_fault un ok' st inj ha bad)
  · exact fun h => h.elim (K.upgrade un st (fun _ he => Bool.or_eq_true_iff.mpr (Or.inl he)))
      (K.upgrade un st (fun _ he => Bool.or_eq_true_iff.mpr (Or.inr he)))

omit [DecidableEq V] in
theorem intersection_law {I : List Head} {m m' : E → Bool} {s t : Nat}
    (ok : K.Eligible I s m) (ok' : K.Eligible I s m') (st : s ≤ t)
    (dis : ∀ d, m d = true → m' d ≠ true) (a : Tree) :
    (K.raised m t).Legal I a ∧ (K.raised m' t).Legal I a ↔ K.Legal I a := by
  constructor
  · rintro ⟨h,h'⟩
    apply Classical.byContradiction
    intro base
    obtain ⟨i,bad⟩ := K.illegal_fault (I := I) (fun j ne => (h j ne).1) base
    exact dis _ (K.fault_description ok h bad).1 (K.fault_description ok' h' bad).1
  exact fun h => ⟨K.baseline ok st h,K.baseline ok' st h⟩

end Knuth.SpineBook
#print axioms Knuth.SpineBook.union_law
#print axioms Knuth.SpineBook.intersection_law

