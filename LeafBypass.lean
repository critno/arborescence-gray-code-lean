import HardCases
import CutNormalization
set_option autoImplicit false
namespace Knuth
variable {V E : Type} (G : Digraph V E) (r : V) [DecidableEq V] [DecidableEq E]
local notation "Tree" => ParentMap G r
local notation "Head" => {y : V // y ≠ r}


/-- An intrinsic endpoint condition, also meaningful when the walk is empty. -/
def Terminal (p : List E) (m : V) : Prop :=
  Walk G r m p ∧ ∀ d, G.tail d = m → G.head d ∈ r :: p.map G.head

omit [DecidableEq V] [DecidableEq E] in
theorem selected_below (a : Tree) {s t : V} {p : List E} (w : Walk G s t p)
    (sel : Extends G r a p) : Below G r a s t := by
  induction w with
  | nil => exact .refl
  | cons d w ih =>
    have step : Below G r a (G.tail d) (G.head d) := by
      obtain ⟨x,ex⟩ := sel d List.mem_cons_self
      rw [← ex,(a x).property]
      exact .step x .refl
    exact below_trans G r a step (ih (fun e he => sel e (List.mem_cons_of_mem _ he)))

omit [DecidableEq V] [DecidableEq E] in
theorem path_heads_above (a : Tree) {m : V} {p : List E} (w : Walk G r m p)
    (sel : Extends G r a p) (k : Head) (km : k.val ∈ p.map G.head) :
    Below G r a k.val m := by
  obtain ⟨d,pre,post,eq,_,_,wp⟩ := split_walk_at_head G w k.val km
  apply selected_below G r a wp
  intro e he
  apply sel
  rw [eq]
  exact List.mem_append_right _ (List.mem_cons_of_mem _ he)

omit [DecidableEq E] in
theorem replace_same_or_adj (a b : Tree) (h : a = b ∨ Exchange G r a b)
    (k : Head) : replace G r a k (b k) = a ∨ replace G r a k (b k) = b := by
  by_cases eq : a k = b k
  · left
    funext i
    by_cases e : i = k
    · subst i
      exact (replace_at G r a k _).trans eq.symm
    exact replace_away G r a k _ i e
  · right
    rcases h with e|h
    · exact False.elim (eq (congrArg (fun x : Tree => x k) e))
    funext i
    by_cases e : i = k
    · subst i; exact replace_at G r a k _
    exact (replace_away G r a k _ i e).trans
      (Subtype.ext (exchange_at_of_diff G r a b k h eq i e))

def Leaf (a : Tree) (m : Head) : Prop := ∀ i, G.tail (a i).val ≠ m.val

/- m stays a leaf not just in a tree extending the maximal path, but
    throughout its closed exchange neighbourhood. Otherwise a single
    change would install an arc back up the old path and create a cycle. -/
omit [DecidableEq E] in
theorem terminal_neighbour_leaf (a b : Tree) (ha : Valid G r a) (hb : Valid G r b)
    (ab : a = b ∨ Exchange G r a b) (m : Head) {p : List E} (term : Terminal G r p m.val)
    (sel : Extends G r a p) : Leaf G r b m := by
  intro k back
  have v : Valid G r (replace G r a k (b k)) := by
    rcases replace_same_or_adj G r a b ab k with eq | eq
    · exact eq.symm ▸ ha
    · exact eq.symm ▸ hb
  have av := (valid_replace_iff_avoid G r a k (b k) ha).mp v
  rw [back] at av
  have hk := term.2 _ back
  rw [(b k).property] at hk
  exact avoid_below_absurd G r a k
    (path_heads_above G r a term.1 sel k ((List.mem_cons.mp hk).resolve_left k.property)) av

omit [DecidableEq E] in
theorem leaf_switch (a : Tree) (ha : Valid G r a) (m : Head) (leaf : Leaf G r a m)
    (d : {e : E // G.head e = m.val}) (ne : G.tail d.val ≠ m.val) :
    Valid G r (replace G r a m d) := by
  have aux : ∀ v, Reach G r a v → v ≠ m.val → Avoid G r a m v := by
    intro v h
    induction h with
    | root => exact fun _ => .root
    | step x _ ih => exact fun diff => .step x (fun eq => diff (congrArg Subtype.val eq)) (ih (leaf x))
  exact valid_replace_of_avoid G r a m d ha (aux _ ((valid_iff_reach G r a).mp ha _) ne)

def RowBypass (x : Head) (f : {d : E // G.head d = x.val}) (X a b : Tree) : Prop :=
  ∃ l : List Tree, l.head? = some a ∧ l.getLast? = some b ∧ Adjacent (Exchange G r) l ∧
    ∀ t ∈ l, Valid G r t ∧ t x = f ∧ t ≠ X

omit [DecidableEq E] in
theorem bypass_symm {x : Head} {f : {d : E // G.head d = x.val}} {X a b : Tree}
    (ab : RowBypass G r x f X a b) : RowBypass G r x f X b a := by
  obtain ⟨l,a1,a2,a3,a4⟩ := ab
  exact ⟨l.reverse,by simpa only [List.head?_reverse],by simpa only [List.getLast?_reverse],
    adjacent_reverse (fun _ _ => exchange_symm G r) l a3,fun t ht => a4 t (List.mem_reverse.mp ht)⟩

omit [DecidableEq E] in
theorem bypass_trans {x : Head} {f : {d : E // G.head d = x.val}} {X a b c : Tree}
    (ab : RowBypass G r x f X a b) (bc : RowBypass G r x f X b c) :
    RowBypass G r x f X a c := by
  obtain ⟨l,la,lb,ladj,lmem⟩ := ab
  obtain ⟨m,mb,mc,madj,mmem⟩ := bc
  obtain ⟨p,hp⟩ := List.getLast?_eq_some_iff.mp lb
  subst l
  have q := append_last_adj p b ladj
  refine ⟨p ++ m,?_,?_,adjacent_append _ _ q.1 madj ?_,?_⟩
  · simpa [List.head?_append,mb] using la
  · simp [List.getLast?_append,mc]
  · intro i j hi hj
    have e : b = j := Option.some.inj (mb.symm.trans hj)
    subst j
    exact q.2 i hi
  · intro t ht
    rcases List.mem_append.mp ht with h | h
    · exact lmem t (List.mem_append_left _ h)
    · exact mmem t h

section
variable (vs : List V) (nd : vs.Nodup) (cov : ∀ y, y ∈ vs)
include nd cov

theorem bypass_shared (x : Head) (f : {d : E // G.head d = x.val}) (X a b : Tree)
    (ha : Valid G r a) (hb : Valid G r b) (ax : a x = f) (bx : b x = f)
    (k : Head) (ak : a k ≠ X k) (bk : b k ≠ X k) :
    RowBypass G r x f X a b := by
  obtain ⟨l,hd,tl,adj,_,mem⟩ := exchange_path_hamming G r (select (fun y => y ≠ r) vs)
    (nodup_select _ _ nd) (fun z => (mem_select _ _ z).mpr (cov _)) a b ha hb
  refine ⟨l,hd,tl,adj,?_⟩
  intro t ht
  obtain ⟨v,s⟩ := mem t ht
  refine ⟨v,(s x).elim (fun e => e.trans ax) (fun e => e.trans bx),?_⟩
  intro eq
  subst t
  exact (s k).elim (fun e => ak e.symm) (fun e => bk e.symm)

theorem first_hamming_move (a b : Tree) (ha : Valid G r a) (hb : Valid G r b)
    (ne : b ≠ a) :
    ∃ z, Valid G r z ∧ Exchange G r a z ∧ ∀ k, z k = a k ∨ z k = b k := by
  obtain ⟨l,hd,tl,adj,_,mem⟩ := exchange_path_hamming G r (select (fun y => y ≠ r) vs)
    (nodup_select _ _ nd) (fun z => (mem_select _ _ z).mpr (cov _)) a b ha hb
  obtain ⟨tail,rfl⟩ := List.head?_eq_some_iff.mp hd
  cases tail with
  | nil => exact False.elim (ne (Option.some.inj tl.symm))
  | cons z l =>
    have hz := mem z (by simp)
    exact ⟨z,hz.1,adj.1,hz.2⟩

/-- For an arbitrary maximal root path ending *after* the frozen head x, no
    tree extending that path can disconnect the row graph. The auxiliary
    bypass uses a common alternative incoming arc at the terminal m. -/
theorem terminal_bypass (red : Reduced G r)
    (x : Head) (f : {d : E // G.head d = x.val}) (X : Tree)
    (hX : Valid G r X) (xf : X x = f)
    (m : Head) (xm : x ≠ m) {p : List E} (term : Terminal G r p m.val)
    (sel : Extends G r X p)
    (a b : Tree) (ha : Valid G r a) (hb : Valid G r b) (ax : a x = f) (bx : b x = f)
    (an : a ≠ X) (bn : b ≠ X) : RowBypass G r x f X a b := by
  obtain ⟨C,hC,cm⟩ := red.mobile m (X m)
  let A := replace G r X m (C m)
  have ne := no_chosen_loop G r C hC m
  have hv : Valid G r A := leaf_switch G r X hX m
    (terminal_neighbour_leaf G r X X hX hX (Or.inl rfl) m term sel) (C m) ne
  have af : A x = f := (replace_away G r X m (C m) x xm).trans xf
  have am : A m ≠ X m := fun e => cm ((replace_at G r X m (C m)).symm.trans e)
  have hub : ∀ t : Tree, Valid G r t → t x = f → t ≠ X → RowBypass G r x f X A t := by
    intro t ht tf tn
    by_cases tm : t m = X m
    · obtain ⟨z,hz,xz,selz⟩ := first_hamming_move G r vs nd cov X t hX ht tn
      have leaf := terminal_neighbour_leaf G r X z hX hz (Or.inr xz) m term sel
      obtain ⟨k,kn,_⟩ := xz
      have zk : z k ≠ X k := fun e => kn (congrArg Subtype.val e.symm)
      have tk : t k ≠ X k := fun e => zk (((selz k).resolve_left zk).trans e)
      have km : k ≠ m := by intro eq; subst k; exact tk tm
      let B := replace G r z m (C m)
      have vb : Valid G r B := leaf_switch G r z hz m leaf _ ne
      have bf : B x = f := (replace_away G r z m (C m) x xm).trans
        ((selz x).elim (fun e => e.trans xf) (fun e => e.trans tf))
      have bm : B m ≠ X m := fun e => cm ((replace_at G r z m (C m)).symm.trans e)
      have bk : B k ≠ X k := fun e => zk ((replace_away G r z m _ k km).symm.trans e)
      exact bypass_trans G r (bypass_shared G r vs nd cov x f X A B hv vb af bf m am bm)
        (bypass_shared G r vs nd cov x f X B t vb ht bf tf k bk tk)
    · exact bypass_shared G r vs nd cov x f X A t hv ht af tf m am tm
  exact bypass_trans G r (bypass_symm G r (hub a ha ax an)) (hub b hb bx bn)

end
end Knuth
#print axioms Knuth.terminal_neighbour_leaf
#print axioms Knuth.terminal_bypass

