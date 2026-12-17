import Pruning
import InteriorSeam
set_option autoImplicit false
namespace Knuth

section Polar
variable {A : Type}
def switchRow (flag : A → Bool) (p : Bool × A) : Bool × A :=
  (if flag p.2 then !p.1 else p.1,p.2)

theorem switch_involution (flag : A → Bool) (p : Bool × A) :
    switchRow flag (switchRow flag p) = p := by
  cases p with
  | mk b x => cases h : flag x <;> simp [switchRow,h]

theorem switch_valid (flag : A → Bool) (Q : List A) (p : Bool × A) :
    ((switchRow flag p).2 ∈ Q ∧ ((switchRow flag p).1 = true → flag (switchRow flag p).2 = true)) ↔
    (p.2 ∈ Q ∧ (p.1 = true → flag p.2 = true)) := by
  cases p with
  | mk b x => cases h : flag x <;> simp [switchRow,h]

theorem switch_move (flag : A → Bool) (R : A → A → Prop) (p q : Bool × A)
    (h : SegmentMove flag R p q) :
    SegmentMove flag R (switchRow flag p) (switchRow flag q) := by
  rcases h with ⟨s,hp,ne⟩ | ⟨e,req⟩
  · refine Or.inl ⟨s,hp,?_⟩
    have hq := s ▸ hp
    simpa [switchRow,hp,show flag q.2 = true from hq] using ne
  · refine Or.inr ⟨e,?_⟩
    change flag p.2 = true → flag q.2 = true → _
    intro a b
    simp [switchRow,a,b,req a b]

theorem switch_front (flag : A → Bool) (R : A → A → Prop) (Q : List A)
    (Y X : A) (yf : flag Y = true) (xf : flag X = true) (b c : Bool)
    (p : List (Bool × A)) (hd : p.head? = some (b,Y)) (tl : p.getLast? = some (c,X))
    (adj : Adjacent (SegmentMove flag R) p) (nd : p.Nodup)
    (cov : ∀ t, t ∈ p ↔ t.2 ∈ Q ∧ (t.1 = true → flag t.2 = true)) :
    ∃ out : List (Bool × A), out.head? = some (!b,Y) ∧ out.getLast? = some (!c,X) ∧
      Adjacent (SegmentMove flag R) out ∧ out.Nodup ∧
      (∀ t, t ∈ out ↔ t.2 ∈ Q ∧ (t.1 = true → flag t.2 = true)) := by
  refine ⟨p.map (switchRow flag),?_,?_,adjacent_map _ (switch_move flag R) _ adj,
    nodup_map_mem _ _ nd ?_,?_⟩
  · rw [List.head?_map,hd]; simp [switchRow,yf]
  · rw [List.getLast?_map,tl]; simp [switchRow,xf]
  · intro u _ v _ eq
    simpa only [switch_involution] using congrArg (switchRow flag) eq
  · intro t
    constructor
    · intro m
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp m
      exact (switch_valid flag Q u).mpr ((cov u).mp hu)
    · intro h
      exact List.mem_map.mpr ⟨switchRow flag t,(cov _).mpr ((switch_valid flag Q t).mpr h),
        switch_involution flag t⟩
end Polar

variable {V E : Type} (G : Digraph V E) (r : V) [DecidableEq V] [DecidableEq E]
local notation "Tree" => ParentMap G r
local notation "Head" => {y : V // y ≠ r}

/-- The shortest exchange path can be used as a simple path, not just a
    parity walk. After its first change all subsequent vertices retain
    that new coordinate. -/
theorem simple_hamming_path
    (coords : List {x : V // x ≠ r}) (nodup : coords.Nodup)
    (complete : ∀ x, x ∈ coords)
    (a b : ParentMap G r) (ha : Valid G r a) (hb : Valid G r b) :
    ∃ l, l.head? = some a ∧ l.getLast? = some b ∧ Adjacent (Exchange G r) l ∧
      l.Nodup ∧ l.length = coords.countP (diffMark G r a b) + 1 ∧
      (∀ t ∈ l, Valid G r t ∧ ∀ x, t x = a x ∨ t x = b x) := by
  classical
  by_cases eq : a = b
  · subst b
    refine ⟨[a],rfl,rfl,trivial,by simp,?_,?_⟩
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
    obtain ⟨l,h1,h2,h3,hnd,h4,h5⟩ := simple_hamming_path coords nodup complete a' b ha' hb
    have hstep : Exchange G r a a' := exchange_replace G r a x (b x)
      (fun he => hx (Subtype.ext he))
    refine ⟨a::l,rfl,?_,?_,?_,?_,?_⟩
    · cases l with
      | nil => cases h1
      | cons p ps => exact h2
    · cases l with
      | nil => cases h1
      | cons p ps =>
          have he : p = a' := Option.some.inj h1
          subst p
          exact ⟨hstep,h3⟩
    · apply List.nodup_cons.mpr
      refine ⟨?_,hnd⟩
      intro haIn
      apply hx
      rcases (h5 a haIn).2 x with eq | eq
      · exact eq.trans (replace_at G r a x (b x))
      · exact eq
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


def EvenRoute (flag : Tree → Bool) (rows : List Tree) (Y X : Tree) : Prop :=
  ∃ l, l.head? = some Y ∧ l.getLast? = some X ∧ Adjacent (Exchange G r) l ∧ l.Nodup ∧
    (∀ t ∈ l, t ∈ rows ∧ flag t = true) ∧ ∃ k, l.length = k+k+1

theorem interior_front (x : Head) (e f : {e : E // G.head e = x.val})
    (rows tail : List Tree) (Y X T q : Tree)
    (hd : rows.head? = some Y) (sep : rows.getLast? = some T)
    (base : DeletionOrder G r x e (rows ++ tail))
    (all : ∀ t ∈ rows, t x = f)
    (ev : EvenRoute G r (rowFlag G r x f) rows Y X)
    (tl : (T::tail).getLast? = some q)
    (returnPath : ∃ l, l.head? = some q ∧ l.getLast? = some T ∧ Adjacent (Exchange G r) l ∧
        ∀ t ∈ l, t ∈ T::tail ∧ t x = f) :
    Front G r x f (rows ++ tail) false Y X := by
  classical
  obtain ⟨p,ph,pt,pa,pn,pm,pe⟩ := ev
  obtain ⟨l,lh,lt,la,lm⟩ := returnPath
  have y : rowFlag G r x f Y = true := by
    obtain ⟨_,rfl⟩ := List.head?_eq_some_iff.mp ph
    exact (pm Y List.mem_cons_self).2
  have z := (pm X (List.mem_of_getLast? pt)).2
  obtain ⟨front,fh,ft,fa,fn,fm⟩ := parity_splice_interior_separator (Exchange G r)
    (fun _ _ => exchange_symm G r) (rowFlag G r x f) rows tail p l Y X T q hd sep base.2.2 base.1
    (fun t ht => (rowFlag_iff G r x f t).mpr (all t ht)) ph pt pa pn (fun t ht => (pm t ht).1)
    pe tl lh lt la (fun t ht => ⟨(lm t ht).1,(rowFlag_iff G r x f t).mpr (lm t ht).2⟩)
  exact switch_front _ _ _ Y X y z true false front fh ft fa fn fm

theorem hamming_front (vs : List V) (nd : vs.Nodup) (cov : ∀ z, z ∈ vs)
    (x : Head) (e f : {d : E // G.head d = x.val}) (ne : f ≠ e)
    (Q : List Tree) (base : DeletionOrder G r x e Q) (Y X : Tree)
    (hd : Q.head? = some Y) (all : ∀ t ∈ Q, t x = f)
    (vx : Valid G r X) (xf : X x = f)
    (ev : ∃ k, (select (fun y => y ≠ r) vs).countP (diffMark G r Y X) = k+k) :
    Front G r x f Q false Y X := by
  obtain ⟨tail,rfl⟩ := List.head?_eq_some_iff.mp hd
  let Q := Y :: tail
  have vy := ((base.2.1 Y).mp List.mem_cons_self).1
  have yf := all Y List.mem_cons_self
  obtain ⟨k,he⟩ := ev
  obtain ⟨p,ph,pt,pa,pn,len,m⟩ := simple_hamming_path G r (select (fun y => y ≠ r) vs)
    (nodup_select _ _ nd) (fun z => (mem_select _ _ z).mpr (cov _)) Y X vy vx
  have route : EvenRoute G r (rowFlag G r x f) Q Y X := by
    refine ⟨p,ph,pt,pa,pn,?_,k,len.trans (congrArg (fun n => n+1) he)⟩
    intro t ht
    obtain ⟨hv,s⟩ := m t ht
    have tf := (s x).elim (fun eq => eq.trans yf) (fun eq => eq.trans xf)
    exact ⟨(base.2.1 t).mpr ⟨hv,fun h => ne (tf.symm.trans h)⟩,(rowFlag_iff _ _ _ _ _).mpr tf⟩
  obtain ⟨q,tl⟩ := Option.ne_none_iff_exists'.mp (show Q.getLast? ≠ none by simp [Q])
  have hq := all q (List.mem_of_getLast? tl)
  have bare : DeletionOrder G r x e (Q ++ []) := by rw [List.append_nil]; exact base
  have out := interior_front G r x e f Q [] Y X q q rfl tl bare all route rfl
    ⟨[q],rfl,rfl,trivial,fun t ht => ⟨ht,(List.mem_singleton.mp ht).symm ▸ hq⟩⟩
  rw [List.append_nil] at out
  exact out

/-- For two labels at the chosen head, an auxiliary seam at even Hamming
   distance from the prescribed first row suffices, on arbitrary graphs. -/
theorem binary_seam_works (vs : List V) (nd : vs.Nodup) (cov : ∀ z, z ∈ vs)
    (x : Head) (e f : {d : E // G.head d = x.val}) (ne : f ≠ e) (he : G.tail e.val = r)
    (Q : List Tree) (base : DeletionOrder G r x e Q) (Y X : Tree)
    (hd : Q.head? = some Y) (binary : ∀ d : {d : E // G.head d = x.val}, d = e ∨ d = f)
    (s : Seam G r x e f X)
    (ev : ∃ k, (select (fun y => y ≠ r) vs).countP (diffMark G r Y X) = k+k) :
    GrayFrom G r Y := by
  have all : ∀ t ∈ Q, t x = f := fun t ht =>
    (binary (t x)).resolve_left ((base.2.1 t).mp ht).2
  have front := hamming_front G r vs nd cov x e f ne Q base Y X hd all s.1 s.2.1 ev
  exact complete_front G r x e f he ne Q base false Y X s front

end Knuth
#print axioms Knuth.simple_hamming_path
#print axioms Knuth.interior_front
#print axioms Knuth.binary_seam_works
