import CliqueStrip
import TwoOutside
set_option autoImplicit false
namespace Knuth
variable {V E : Type} (G : Digraph V E) (r : V) [DecidableEq V] [DecidableEq E]
local notation "Tree" => ParentMap G r
local notation "Head" => {y : V // y ≠ r}


/-- A non-default incoming label is either unconditional (none) or it
    requires a changed, later position not exceeding its threshold. -/
structure SpineBook where
  base : Tree
  rank : Head → Nat
  thresh : ∀ i : Head, {d : E // G.head d = i.val} → Option Nat

omit [DecidableEq E] in
theorem labels_listed {n : Nat} (red : Reduced G r) (bd : TreeBound G r n)
    (i : Head) : Listed (fun _ : {d : E // G.head d = i.val} => True) := by
  obtain ⟨l,_,mem⟩ := listed_by_bound (Valid G r) n bd
  apply listed_of_cover (l.map (fun t : Tree => t i))
  intro g _
  obtain ⟨w,vw,sw⟩ := red.used g.val
  exact List.mem_map.mpr ⟨w,(mem w).mpr vw,Subtype.ext (chosen_identify G r w i sw g.property)⟩

omit [DecidableEq V] [DecidableEq E] in
theorem exchange_where_fixed {a b : Tree} {i : Head}
    (same : ∀ j, j ≠ i → a j = b j) (ne : a ≠ b) : Exchange G r a b := by
  refine ⟨i,?_,fun j h => congrArg Subtype.val (same j h)⟩
  intro eq
  apply ne
  funext j
  by_cases h : j = i
  · subst j; exact Subtype.ext eq
  exact same j h

omit [DecidableEq E] in
theorem replace_recover (a : Tree) (i : Head) (d : {e : E // G.head e = i.val}) :
    replace G r (replace G r a i d) i (a i) = a := by
  funext j
  by_cases h : j = i
  · subst j; exact replace_at G r _ i _
  rw [replace_away G r _ i _ j h,replace_away G r _ i _ j h]

omit [DecidableEq E] in
theorem shared_replace_move (i : Head) (a b : Tree)
    (d : {e : E // G.head e = i.val}) (ex : Exchange G r a b) (eq : a i = b i) :
    Exchange G r (replace G r a i d) (replace G r b i d) := by
  obtain ⟨h,fl⟩ := flip_at_exists G r a b ex
  have hi : h ≠ i := by intro e; subst h; exact fl.diff eq
  refine ⟨h,?_,?_⟩
  · rw [replace_away G r _ i _ h hi,replace_away G r _ i _ h hi]
    exact fun e => fl.diff (Subtype.ext e)
  · intro y yh
    by_cases yi : y = i
    · subst y; rw [replace_at G r _ i _,replace_at G r _ i _]
    rw [replace_away G r _ i _ y yi,replace_away G r _ i _ y yi,fl.same y yh]

end Knuth
namespace Knuth.SpineBook
variable {V E : Type} {G : Digraph V E} {r : V} [DecidableEq V] [DecidableEq E]
local notation "Tree" => ParentMap G r
local notation "Head" => {y : V // y ≠ r}
variable (K : SpineBook G r)

def Legal (I : List Head) (a : Tree) : Prop :=
  ∀ i, a i ≠ K.base i → i ∈ I ∧
    ∀ h : Nat, K.thresh i (a i) = some h →
      ∃ j, K.rank i < K.rank j ∧ K.rank j ≤ h ∧ a j ≠ K.base j

def Active (a : Tree) (h : Nat) : Prop :=
  ∃ j, K.rank j ≤ h ∧ a j ≠ K.base j

def Enabled (i : Head) (a : Tree) (g : {e : E // G.head e = i.val}) : Prop :=
  g ≠ K.base i ∧ ∀ h, K.thresh i g = some h → K.Active a h

structure Order (I : List Head) (L : List Tree) : Prop where
  hd : L.head? = some K.base
  nd : L.Nodup
  adj : Adjacent (Exchange G r) L
  mem : ∀ a, a ∈ L ↔ K.Legal I a
  mono : L.Pairwise (fun a b => ∀ h : Nat, K.Active a h → K.Active b h)

omit [DecidableEq V] [DecidableEq E] in
theorem legal_base (I : List Head) : K.Legal I K.base :=
  fun _ h => False.elim (h rfl)

omit [DecidableEq V] [DecidableEq E] in
theorem outside {I : List Head} {a : Tree} (ha : K.Legal I a) {i : Head}
    (off : i ∉ I) : a i = K.base i :=
  Classical.byContradiction (fun h => off (ha i h).1)

omit [DecidableEq V] [DecidableEq E] in
theorem new_low {I : List Head} {i : Head} (early : ∀ j ∈ I, K.rank i < K.rank j) :
    i ∉ I := fun h => Nat.lt_irrefl _ (early i h)

omit [DecidableEq E] in
theorem add_change {I : List Head} {i : Head} (early : ∀ j ∈ I, K.rank i < K.rank j)
    (a : Tree) (ha : K.Legal I a) (g : {d : E // G.head d = i.val}) (en : K.Enabled i a g) :
    K.Legal (i::I) (replace G r a i g) := by
  intro j ne
  by_cases ji : j = i
  · subst j
    refine ⟨List.mem_cons_self,?_⟩
    rw [replace_at]
    intro h ht
    obtain ⟨k,kh,kn⟩ := en.2 h ht
    have ik := early k (ha k kn).1
    exact ⟨k,ik,kh,by rw [replace_away G r a i g k (fun e => by rw [e] at ik; omega)];exact kn⟩
  · rw [replace_away G r a i g j ji] at ne ⊢
    obtain ⟨m,d⟩ := ha j ne
    refine ⟨List.mem_cons_of_mem _ m,?_⟩
    intro h ht
    obtain ⟨k,jk,kh,kn⟩ := d h ht
    have ki : k ≠ i := fun e => K.new_low early (e ▸ (ha k kn).1)
    exact ⟨k,jk,kh,by rw [replace_away G r a i g k ki];exact kn⟩

omit [DecidableEq E] in
theorem remove_low {I : List Head} {i : Head} (early : ∀ j ∈ I, K.rank i < K.rank j)
    (a : Tree) (ha : K.Legal (i::I) a) :
    K.Legal I (replace G r a i (K.base i)) := by
  intro j ne
  have ji : j ≠ i := by intro e; subst j; exact ne (replace_at G r _ _ _)
  rw [replace_away G r a i _ j ji] at ne ⊢
  obtain ⟨m,d⟩ := ha j ne
  have jm := (List.mem_cons.mp m).resolve_left ji
  have ij := early j jm
  refine ⟨jm,?_⟩
  intro h ht
  obtain ⟨k,jk,kh,kn⟩ := d h ht
  have ki : k ≠ i := by intro e; rw [e] at jk;omega
  exact ⟨k,jk,kh,by rw [replace_away G r a i _ k ki];exact kn⟩

omit [DecidableEq E] in
theorem old_or_new {I : List Head} {i : Head} (early : ∀ j ∈ I, K.rank i < K.rank j)
    (a : Tree) (ha : K.Legal (i::I) a) :
    K.Legal I a ∨ ∃ b, K.Legal I b ∧ K.Enabled i b (a i) ∧ replace G r b i (a i) = a := by
  have old := K.remove_low early a ha
  by_cases eq : a i = K.base i
  · left
    have same : replace G r a i (K.base i) = a := by
      funext j
      by_cases ji : j = i
      · subst j; exact (replace_at G r _ _ _).trans eq.symm
      exact replace_away G r _ _ _ _ ji
    exact same ▸ old
  right
  refine ⟨_,old,⟨eq,?_⟩,replace_recover G r _ _ _⟩
  intro h ht
  obtain ⟨k,ik,kh,kn⟩ := (ha i eq).2 h ht
  have ki : k ≠ i := by intro e; rw [e] at ik;omega
  exact ⟨k,kh,by rw [replace_away G r a i _ k ki];exact kn⟩

end Knuth.SpineBook
#print axioms Knuth.SpineBook.old_or_new

