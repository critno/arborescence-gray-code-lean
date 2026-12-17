import Knuth
set_option autoImplicit false
namespace Knuth
universe u v
variable {V : Type u} {E : Type v} (G : Digraph V E) (r : V)
local notation "Head" => {x : V // x ≠ r}
local notation "Tree" => ParentMap G r

inductive Below (a : Tree) (z : V) : V → Prop where
  | refl : Below a z z
  | step (x : Head) : Below a z (G.tail (a x).val) → Below a z x.val

theorem avoid_ne (a : Tree) (h : Head) {x : V}
    (p : Avoid G r a h x) : x ≠ h.val := by
  cases p with
  | root => exact Ne.symm h.property
  | step z hn _ => exact fun e => hn (Subtype.ext e)

theorem cut_avoid_view (a : Tree) (h : Head) {x : V}
    (p : Avoid G r a h x) : x = r ∨
      ∃ k : Head, k.val = x ∧ k ≠ h ∧ Avoid G r a h (G.tail (a k).val) := by
  cases p with
  | root => exact Or.inl rfl
  | step k hn p => exact Or.inr ⟨k,rfl,hn,p⟩

theorem avoid_below_absurd (a : Tree) (h : Head) {x : V}
    (d : Below G r a h.val x) (p : Avoid G r a h x) : False := by
  induction d with
  | refl => exact avoid_ne G r a h p rfl
  | step z d ih =>
    rcases cut_avoid_view G r a h p with eq | ⟨y, eq, _, q⟩
    · exact z.property eq
    · have e : y = z := Subtype.ext eq
      subst y
      exact ih q

theorem reach_avoid_or_below (a : Tree) (h : Head) {x : V}
    (p : Reach G r a x) : Avoid G r a h x ∨ Below G r a h.val x := by
  classical
  induction p with
  | root => exact Or.inl .root
  | step y _ ih =>
    rcases ih with p | d
    · by_cases he : y = h
      · subst y; exact Or.inr .refl
      · exact Or.inl (.step y he p)
    · exact Or.inr (.step y d)

theorem below_trans (a : Tree) {x y z : V}
    (p : Below G r a x y) (q : Below G r a y z) : Below G r a x z := by
  induction q with
  | refl => exact p
  | step t _ ih => exact .step t ih

variable [DecidableEq V]

theorem first_entry_below (a b : Tree) (ha : Valid G r a) (h : Head)
    (hd : a h ≠ b h) {z : V} (q : Reach G r b z)
    (inside : Below G r a h.val z) :
    ∃ k : Head, Below G r a h.val k.val ∧
      Avoid G r a h (G.tail (b k).val) ∧ a k ≠ b k := by
  classical
  induction q with
  | root => exact False.elim (avoid_below_absurd G r a h inside .root)
  | step k q ih =>
    rcases reach_avoid_or_below G r a h ((valid_iff_reach G r a).1 ha (G.tail (b k).val)) with p | d
    · refine ⟨k, inside, p, ?_⟩
      by_cases he : k = h
      · subst k; exact hd
      · intro eq
        have pa : Avoid G r a h (G.tail (a k).val) := by rw [eq]; exact p
        exact avoid_below_absurd G r a h inside (.step k he pa)
    · exact ih d

theorem avoidance_below (a : Tree) (ha : Valid G r a) (h k : Head)
    (hk : Below G r a h.val k.val) {z : V}
    (p : Avoid G r a h z) : Avoid G r a k z := by
  rcases reach_avoid_or_below G r a k ((valid_iff_reach G r a).1 ha z) with q | d
  · exact q
  · exact False.elim (avoid_below_absurd G r a h (below_trans G r a hk d) p)

theorem first_entry_localization (a b : Tree) (ha : Valid G r a)
    (hb : Valid G r b) (h : Head) (hd : a h ≠ b h)
    (coords : List Head) (hn : coords.Nodup) (hc : ∀ x, x ∈ coords) :
    ∃ k : Head, Below G r a h.val k.val ∧ Avoid G r a h (G.tail (b k).val) ∧
      Exchange G r a (replace G r a k (b k)) ∧
      ∃ l : List Tree, l.head? = some (replace G r a k (b k)) ∧
        l.getLast? = some b ∧ Adjacent (Exchange G r) l ∧
        (∀ t ∈ l, Valid G r t ∧ t k = b k ∧ t ≠ a) := by
  classical
  have q := (valid_iff_reach G r b).1 hb h.val
  obtain ⟨k,d,p,ne⟩ := first_entry_below G r a b ha h hd q .refl
  have hv := valid_replace_of_avoid G r a k (b k) ha (avoidance_below G r a ha h k d p)
  obtain ⟨l,h₁,h₂,h₃,_,h₅⟩ :=
    exchange_path_hamming G r coords hn hc _ b hv hb
  refine ⟨k,d,p,exchange_replace G r a k (b k) (fun eq => ne (Subtype.ext eq)),l,h₁,h₂,h₃,?_⟩
  intro t ht
  have htK : t k = b k := ((h₅ t ht).2 k).elim (fun eq => eq.trans (replace_at G r a k (b k))) id
  exact ⟨(h₅ t ht).1, htK, fun eq => ne (eq ▸ htK)⟩

#print axioms first_entry_localization
theorem other_avoid_transport (a : Tree) (x y : Head)
    (f : {e : E // G.head e = y.val}) {z : V}
    (px : Avoid G r a x z) (py : Avoid G r a y z) :
    Avoid G r (replace G r a y f) x z := by
  induction px with
  | root => exact .root
  | step k kn q ih =>
    rcases cut_avoid_view G r a y py with eq | ⟨j,eq,hn,p⟩
    · exact False.elim (k.property eq)
    · have he : j = k := Subtype.ext eq
      subst j
      exact .step k kn (by simpa [replace,hn] using ih p)

theorem preserve_other_avoid (a : Tree) (x y : Head) (ne : x ≠ y)
    (f : {e : E // G.head e = y.val})
    (px : Avoid G r a x (G.tail f.val)) (py : Avoid G r a y (G.tail f.val))
    {z : V} (p : Avoid G r a x z) : Avoid G r (replace G r a y f) x z := by
  induction p with
  | root => exact .root
  | step k kn q ih =>
    by_cases eq : k = y
    · subst k
      exact .step y (Ne.symm ne) (by simpa [replace] using other_avoid_transport G r a x y f px py)
    · exact .step k kn (by simpa [replace,eq] using ih)

theorem replace_commute (a : Tree) (x y : Head) (ne : x ≠ y)
    (e : {e : E // G.head e = x.val}) (f : {e : E // G.head e = y.val}) :
    replace G r (replace G r a y f) x e = replace G r (replace G r a x e) y f := by
  funext k
  by_cases hx : k = x
  · subst k; simp [replace,ne]
  by_cases hy : k = y
  · subst k; simp [replace,Ne.symm ne]
  simp [replace,hx,hy]

def CutConnected (a b T : Tree) : Prop :=
  ∃ l : List Tree, l.head? = some a ∧ l.getLast? = some b ∧
    Adjacent (Exchange G r) l ∧ ∀ t ∈ l, Valid G r t ∧ t ≠ T

theorem separated_moves_mutual (a : Tree) (ha : Valid G r a)
    (x y : Head) (e : {e : E // G.head e = x.val}) (f : {e : E // G.head e = y.val})
    (ex : a x ≠ e) (fy : a y ≠ f)
    (hx : Valid G r (replace G r a x e)) (hy : Valid G r (replace G r a y f))
    (sep : ¬CutConnected G r (replace G r a x e) (replace G r a y f) a) :
    x ≠ y ∧ Below G r a x.val (G.tail f.val) ∧ Below G r a y.val (G.tail e.val) := by
  have ax : replace G r a x e ≠ a := fun he => ex ((congrFun he x).symm.trans (replace_at G r a x e))
  have ay : replace G r a y f ≠ a := fun he => fy ((congrFun he y).symm.trans (replace_at G r a y f))
  have ne : x ≠ y := by
    intro eq
    subst y
    by_cases ef : e = f
    · subst f
      apply sep
      exact ⟨[_],rfl,rfl,trivial,fun t ht => by
        have q := List.mem_singleton.mp ht; subst t; exact ⟨hx,ax⟩⟩
    · apply sep
      refine ⟨[_,_],rfl,rfl,⟨?_,trivial⟩,?_⟩
      · have same : replace G r (replace G r a x e) x f = replace G r a x f := by
          funext k
          by_cases hk : k = x <;> simp [replace,hk]
        change Exchange G r (replace G r a x e) (replace G r a x f)
        rw [← same]
        exact exchange_replace G r _ x f (fun h => ef (by simpa [replace] using Subtype.ext h))
      · intro t ht
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
        rcases ht with h | h <;> subst t
        · exact ⟨hx,ax⟩
        · exact ⟨hy,ay⟩
  let b := replace G r (replace G r a y f) x e
  have bc := replace_commute G r a x y ne e f
  have bx : Exchange G r (replace G r a x e) b := by
    change Exchange G r _ (replace G r (replace G r a y f) x e)
    rw [bc]
    exact exchange_replace G r _ y f (fun h => fy (by simpa [replace,Ne.symm ne] using Subtype.ext h))
  have by' : Exchange G r b (replace G r a y f) := by
    apply exchange_symm
    exact exchange_replace G r _ x e (fun h => ex (by simpa [replace,ne] using Subtype.ext h))
  have ba : b ≠ a := fun he => ex ((congrFun he x).symm.trans (replace_at G r _ x e))
  have invalid : ¬Valid G r b := by
    intro hv
    apply sep
    refine ⟨[_,b,_],rfl,rfl,⟨bx,by',trivial⟩,?_⟩
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with h | h | h <;> subst t
    · exact ⟨hx,ax⟩
    · exact ⟨hv,ba⟩
    · exact ⟨hy,ay⟩
  have p := (valid_replace_iff_avoid G r a x e ha).1 hx
  have q := (valid_replace_iff_avoid G r a y f ha).1 hy
  refine ⟨ne,?_,?_⟩
  · rcases reach_avoid_or_below G r a x ((valid_iff_reach G r a).1 ha (G.tail f.val)) with h | h
    · exact False.elim (invalid (valid_replace_of_avoid G r _ x e hy
          (preserve_other_avoid G r a x y ne f h q p)))
    · exact h
  · rcases reach_avoid_or_below G r a y ((valid_iff_reach G r a).1 ha (G.tail e.val)) with h | h
    · apply False.elim
      apply invalid
      change Valid G r (replace G r (replace G r a y f) x e)
      rw [bc]
      exact valid_replace_of_avoid G r _ y f hx
        (preserve_other_avoid G r a y x (Ne.symm ne) e h p q)
    · exact h
#print axioms separated_moves_mutual
theorem append_last_adj {A : Type u} {R : A → A → Prop} (l : List A) (b : A)
    (h : Adjacent R (l ++ [b])) :
    Adjacent R l ∧ ∀ a, l.getLast? = some a → R a b := by
  induction l with
  | nil =>
    exact ⟨trivial, fun _ h => by cases h⟩
  | cons x l ih =>
    cases l with
    | nil => exact ⟨trivial, fun a eq => by cases eq; exact h.1⟩
    | cons y l =>
      have q := ih h.2
      exact ⟨⟨h.1,q.1⟩, q.2⟩

theorem cutConnected_trans {a b c T : Tree}
    (ab : CutConnected G r a b T) (bc : CutConnected G r b c T) :
    CutConnected G r a c T := by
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

theorem cutConnected_symm {a b T : Tree}
    (ab : CutConnected G r a b T) : CutConnected G r b a T := by
  obtain ⟨l,h₁,h₂,h₃,h₄⟩ := ab
  exact ⟨l.reverse,by simpa only [List.head?_reverse],by simpa only [List.getLast?_reverse],
    adjacent_reverse (fun _ _ => exchange_symm G r) l h₃,
    fun t ht => h₄ t (List.mem_reverse.mp ht)⟩

theorem separated_head_incomparable (a b c : Tree)
    (ha : Valid G r a) (hb : Valid G r b) (hc : Valid G r c)
    (x y : Head) (ex : a x ≠ b x) (fy : a y ≠ c y)
    (coords : List Head) (hn : coords.Nodup) (hco : ∀ z, z ∈ coords)
    (sep : ¬CutConnected G r b c a) :
    ¬Below G r a x.val y.val ∧ ¬Below G r a y.val x.val := by
  obtain ⟨k,kx,kavoid,kex,l,l₁,l₂,l₃,lmem⟩ :=
    first_entry_localization G r a b ha hb x ex coords hn hco
  obtain ⟨j,jy,javoid,jex,m,m₁,m₂,m₃,mmem⟩ :=
    first_entry_localization G r a c ha hc y fy coords hn hco
  have kl : CutConnected G r (replace G r a k (b k)) b a :=
    ⟨l,l₁,l₂,l₃,fun t ht => ⟨(lmem t ht).1,(lmem t ht).2.2⟩⟩
  have jm : CutConnected G r (replace G r a j (c j)) c a :=
    ⟨m,m₁,m₂,m₃,fun t ht => ⟨(mmem t ht).1,(mmem t ht).2.2⟩⟩
  have neK : a k ≠ b k := by
    intro eq
    obtain ⟨w,hw,_⟩ := kex
    apply hw
    by_cases h : w = k
    · subst w; simp [replace,eq]
    · simp [replace,h]
  have neJ : a j ≠ c j := by
    intro eq
    obtain ⟨w,hw,_⟩ := jex
    apply hw
    by_cases h : w = j
    · subst w; simp [replace,eq]
    · simp [replace,h]
  have skj : ¬CutConnected G r (replace G r a k (b k)) (replace G r a j (c j)) a :=
    fun p => sep (cutConnected_trans G r (cutConnected_symm G r kl) (cutConnected_trans G r p jm))
  obtain ⟨_,kb,jb⟩ := separated_moves_mutual G r a ha k j (b k) (c j) neK neJ
    (valid_replace_of_avoid G r a k (b k) ha (avoidance_below G r a ha x k kx kavoid))
    (valid_replace_of_avoid G r a j (c j) ha (avoidance_below G r a ha y j jy javoid)) skj
  exact ⟨fun h => avoid_below_absurd G r a x (below_trans G r a (below_trans G r a h jy) jb) kavoid,
    fun h => avoid_below_absurd G r a y (below_trans G r a (below_trans G r a h kx) kb) javoid⟩

#print axioms separated_head_incomparable
omit [DecidableEq V] in
theorem below_view (a : Tree) {x z : V} (p : Below G r a x z) :
    z = x ∨ ∃ k : Head, k.val = z ∧ Below G r a x (G.tail (a k).val) := by
  cases p with
  | refl => exact Or.inl rfl
  | step k q => exact Or.inr ⟨k,rfl,q⟩

omit [DecidableEq V] in
theorem ancestors_compare (a : Tree) {x y z : V}
    (xz : Below G r a x z) (yz : Below G r a y z) :
    Below G r a x y ∨ Below G r a y x := by
  induction xz with
  | refl => exact Or.inr yz
  | step k h ih =>
    rcases below_view G r a yz with eq | ⟨j,eq,d⟩
    · exact Or.inl (eq ▸ Below.step k h)
    · have e : j = k := Subtype.ext eq
      subst j
      exact ih d

theorem localized_opposite_tail (a b : Tree) (ha : Valid G r a) (hb : Valid G r b)
    (x y : Head) (ex : a x ≠ b x) (f : {e : E // G.head e = y.val})
    (fy : a y ≠ f) (hy : Valid G r (replace G r a y f))
    (coords : List Head) (hn : coords.Nodup) (hco : ∀ z, z ∈ coords)
    (sep : ¬CutConnected G r b (replace G r a y f) a) :
    Below G r a x.val (G.tail f.val) := by
  obtain ⟨k,kx,kavoid,kex,l,l₁,l₂,l₃,lmem⟩ :=
    first_entry_localization G r a b ha hb x ex coords hn hco
  have kl : CutConnected G r (replace G r a k (b k)) b a :=
    ⟨l,l₁,l₂,l₃,fun t ht => ⟨(lmem t ht).1,(lmem t ht).2.2⟩⟩
  have neK : a k ≠ b k := by
    intro eq
    obtain ⟨w,hw,_⟩ := kex
    apply hw
    by_cases h : w = k
    · subst w; simp [replace,eq]
    · simp [replace,h]
  have sk : ¬CutConnected G r (replace G r a k (b k)) (replace G r a y f) a :=
    fun p => sep (cutConnected_trans G r (cutConnected_symm G r kl) p)
  obtain ⟨_,below,_⟩ := separated_moves_mutual G r a ha k y (b k) f neK fy
    (valid_replace_of_avoid G r a k (b k) ha (avoidance_below G r a ha x k kx kavoid)) hy sk
  exact below_trans G r a kx below

theorem heads_against_fixed_opposite_comparable (a b c : Tree) (ha : Valid G r a)
    (hb : Valid G r b) (hc : Valid G r c)
    (x z y : Head) (ex : a x ≠ b x) (ez : a z ≠ c z)
    (f : {e : E // G.head e = y.val}) (fy : a y ≠ f)
    (hy : Valid G r (replace G r a y f))
    (coords : List Head) (hn : coords.Nodup) (hco : ∀ v, v ∈ coords)
    (s₁ : ¬CutConnected G r b (replace G r a y f) a)
    (s₂ : ¬CutConnected G r c (replace G r a y f) a) :
    Below G r a x.val z.val ∨ Below G r a z.val x.val :=
  ancestors_compare G r a
    (localized_opposite_tail G r a b ha hb x y ex f fy hy coords hn hco s₁)
    (localized_opposite_tail G r a c ha hc z y ez f fy hy coords hn hco s₂)

theorem no_three_components_changing_heads (a b c d : Tree) (ha : Valid G r a)
    (hb : Valid G r b) (hc : Valid G r c) (hd : Valid G r d)
    (x y z : Head) (ex : a x ≠ b x) (ey : a y ≠ c y) (ez : a z ≠ d z)
    (coords : List Head) (hn : coords.Nodup) (hco : ∀ v, v ∈ coords)
    (s₁ : ¬CutConnected G r b c a)
    (s₂ : ¬CutConnected G r b d a)
    (s₃ : ¬CutConnected G r c d a) : False := by
  obtain ⟨k,_,_,exk,l,l₁,l₂,l₃,lmem⟩ :=
    first_entry_localization G r a d ha hd z ez coords hn hco
  have kd : CutConnected G r (replace G r a k (d k)) d a :=
    ⟨l,l₁,l₂,l₃,fun t ht => ⟨(lmem t ht).1,(lmem t ht).2.2⟩⟩
  have hv : Valid G r (replace G r a k (d k)) :=
    by
    obtain ⟨q,he⟩ := List.head?_eq_some_iff.mp l₁
    exact (lmem _ (he.symm ▸ List.mem_cons_self)).1
  have nk : a k ≠ d k := by
    intro eq
    obtain ⟨w,hw,_⟩ := exk
    apply hw
    by_cases h : w = k
    · subst w; simp [replace,eq]
    · simp [replace,h]
  have bh := fun bk => s₂ (cutConnected_trans G r bk kd)
  have ch := fun ck => s₃ (cutConnected_trans G r ck kd)
  have h := heads_against_fixed_opposite_comparable G r a b c ha hb hc x y k ex ey (d k) nk hv coords hn hco bh ch
  have u := separated_head_incomparable G r a b c ha hb hc x y ex ey coords hn hco s₁
  exact h.elim u.1 u.2

#print axioms heads_against_fixed_opposite_comparable
#print axioms no_three_components_changing_heads
end Knuth
