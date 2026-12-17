import EvenBlocked
import TriangleGate
set_option autoImplicit false
namespace Knuth
variable {V E : Type} (G : Digraph V E) (r : V) [DecidableEq V] [DecidableEq E]
local notation "Tree" => ParentMap G r
local notation "Head" => {y : V // y ≠ r}


def Fibre (x : Head) (f : {d : E // G.head d = x.val}) (a : Tree) : Prop :=
  Valid G r a ∧ a x = f

def Rich (i : Head) : Prop :=
  ∀ (a b : {d : E // G.head d = i.val}), ∃ c : {d : E // G.head d = i.val}, c ≠ a ∧ c ≠ b

def TailUsable (x : Head) (f : {d : E // G.head d = x.val}) (i : Head) : Prop :=
  ∀ g : {d : E // G.head d = i.val}, ∃ t, Fibre G r x f t ∧ t i = g

def RowEdge (x : Head) (f : {d : E // G.head d = x.val}) (a b : Tree) : Prop :=
  Fibre G r x f a ∧ Fibre G r x f b ∧ Exchange G r a b

section Fibre
variable {x i : {y : V // y ≠ r}} {f : {d : E // G.head d = x.val}}
variable {a b : ParentMap G r} {P : List (ParentMap G r)}

omit [DecidableEq E] in
theorem fibre_trip (p : Frontier.Trip (Exchange G r) a b P) (m : ∀ t ∈ P, Fibre G r x f t) :
    Frontier.Trip (RowEdge G r x f) a b P :=
  ⟨p.start,p.finish,by
    simpa only [List.map_id_fun'] using adjacent_map_mem (fun t => t) P p.adj
      (S := RowEdge G r x f) (fun u hu v hv h => ⟨m u hu,m v hv,h⟩)⟩

omit [DecidableEq E] in
theorem fibre_unpack (fa : Fibre G r x f a) (p : Frontier.Trip (RowEdge G r x f) a b P) :
    Frontier.Trip (Exchange G r) a b P ∧ ∀ t ∈ P, Fibre G r x f t := by
  refine ⟨⟨p.start,p.finish,?_⟩,?_⟩
  · simpa only [List.map_id_fun'] using adjacent_map (fun x => x) (S := Exchange G r) (fun _ _ h => h.2.2) P p.adj
  · obtain ⟨l,eq⟩ := List.head?_eq_some_iff.mp p.start
    have adj := p.adj
    rw [eq] at adj ⊢
    clear p eq
    induction l generalizing a with
    | nil =>
      intro t m
      exact (List.mem_singleton.mp m).symm ▸ fa
    | cons z l ih =>
      intro t m
      rcases List.mem_cons.mp m with e|m
      · subst t;exact fa
      exact ih adj.1.2.1 adj.2 t m

omit [DecidableEq E] in
theorem shadow_frame (fi : Fibre G r x f a) (fb : Fibre G r x f b) (i : Head) :
    ∃ c, Fibre G r x f c ∧ ∀ z, Avoid G r a i z ∨ Avoid G r b i z → Avoid G r c i z := by
  classical
  let c : Tree := fun j => if Avoid G r a i j.val then a j else b j
  have left : ∀ z, Avoid G r a i z → Avoid G r c i z := by
    intro z h
    induction h with
    | root => exact .root
    | step j ji h ih => exact .step j ji (by simp only [c,if_pos (Avoid.step j ji h)];exact ih)
  have right : ∀ z, Avoid G r b i z → Avoid G r c i z := by
    intro z h
    induction h with
    | root => exact .root
    | step j ji h ih =>
      by_cases hit : Avoid G r a i j.val
      · exact left _ hit
      exact .step j ji (by simp only [c,if_neg hit];exact ih)
  have live : Valid G r c := by
    apply (valid_iff_reach G r _).mpr
    intro z
    have h := (valid_iff_reach G r b).mp fb.1 z
    induction h with
    | root => exact .root
    | step j h ih =>
      by_cases hit : Avoid G r a i j.val
      · have av := left _ hit
        suffices aux : ∀ y, Avoid G r c i y → Reach G r c y from aux _ av
        intro y hy
        induction hy with
        | root => exact .root
        | step k _ _ t => exact .step k t
      exact .step j (by simp only [c,if_neg hit];exact ih)
  exact ⟨c,⟨live,by simp [c,fi.2,fb.2]⟩,fun z h => h.elim (left z) (right z)⟩

omit [DecidableEq E] in
theorem own_avoid (a : Tree) (va : Valid G r a) (i : Head) : Avoid G r a i (G.tail (a i).val) :=
  agree_ancestors_avoids G r a a va i (fun _ _ => rfl) (validDepth_depth G r a va _)
    (Nat.lt_of_succ_le (Nat.le_of_eq (validDepth_pred G r a va i)))

omit [DecidableEq E] in
theorem rich_clique (ix : i ≠ x) (live : Fibre G r x f a)
    (rich : Rich G r i) (use : TailUsable G r x f i) :
    ∃ K, Gate.Clique (RowEdge G r x f) K ∧
      (∀ t, K t → Fibre G r x f t) ∧ (∀ t, ∃ w, K w ∧ w i ≠ t) := by
  let g₁ := a i
  obtain ⟨g₂,ne₂,_⟩ := rich g₁ g₁
  obtain ⟨g₃,ne₃,ne₄⟩ := rich g₁ g₂
  obtain ⟨b,fb,eb⟩ := use g₂
  obtain ⟨c,fc,ec⟩ := use g₃
  obtain ⟨d,fd,ad⟩ := shadow_frame G r live fb i
  obtain ⟨u,fu,au⟩ := shadow_frame G r fd fc i
  let T : {d : E // G.head d = i.val} → Tree := fun g => replace G r u i g
  let K := fun t => ∃ g, t = T g ∧ (g = g₁ ∨ g = g₂ ∨ g = g₃)
  have valid : ∀ t, K t → Fibre G r x f t := by
    rintro t ⟨g,rfl,m⟩
    refine ⟨valid_replace_of_avoid G r u i g fu.1 ?_,(replace_away G r u i g x (Ne.symm ix)).trans fu.2⟩
    rcases m with e|e|e
    · rw [e]
      exact au _ (Or.inl (ad _ (Or.inl (own_avoid G r a live.1 i))))
    · rw [e,← eb]
      exact au _ (Or.inl (ad _ (Or.inr (own_avoid G r b fb.1 i))))
    · rw [e,← ec]
      exact au _ (Or.inr (own_avoid G r c fc.1 i))
  have m₁ : K (T g₁) := ⟨_,rfl,Or.inl rfl⟩
  have m₂ : K (T g₂) := ⟨_,rfl,Or.inr (Or.inl rfl)⟩
  have m₃ : K (T g₃) := ⟨_,rfl,Or.inr (Or.inr rfl)⟩
  have inj : ∀ g h, T g = T h → g = h := fun g h e =>
    (replace_at G r _ _ _).symm.trans ((congrFun e i).trans (replace_at G r _ _ _))
  refine ⟨K,⟨?_,?_⟩,valid,?_⟩
  · intro t v kt kv ne
    refine ⟨valid _ kt,valid _ kv,?_⟩
    obtain ⟨g,rfl,_⟩ := kt
    obtain ⟨h,rfl,_⟩ := kv
    refine ⟨i,?_,fun j ji => by simp only [T,replace_away G r u i _ j ji]⟩
    intro eq
    have e : g = h := by simpa only [T,replace_at] using Subtype.ext eq
    exact ne (congrArg T e)
  · intro y z
    by_cases h : T g₁ ≠ y ∧ T g₁ ≠ z
    · exact ⟨_,m₁,h⟩
    by_cases h' : T g₂ ≠ y ∧ T g₂ ≠ z
    · exact ⟨_,m₂,h'⟩
    have dif₁ : T g₂ ≠ T g₁ := fun eq => ne₂ (inj _ _ eq)
    have dif₂ : T g₃ ≠ T g₁ := fun eq => ne₃ (inj _ _ eq)
    have dif₃ : T g₃ ≠ T g₂ := fun eq => ne₄ (inj _ _ eq)
    refine ⟨_,m₃,?_⟩
    by_cases eq : T g₁ = y
    · have zy : T g₂ = z := Classical.byContradiction (fun n =>
        h' ⟨fun e => dif₁ (e.trans eq.symm),n⟩)
      exact ⟨fun e => dif₂ (e.trans eq.symm),fun e => dif₃ (e.trans zy.symm)⟩
    have ez : T g₁ = z := Classical.byContradiction (fun n => h ⟨eq,n⟩)
    have ey : T g₂ = y := Classical.byContradiction (fun n =>
      h' ⟨n,fun e => dif₁ (e.trans ez.symm)⟩)
    exact ⟨fun e => dif₃ (e.trans ey.symm),fun e => dif₂ (e.trans ez.symm)⟩
  · intro g
    by_cases h : g₁ = g
    · exact ⟨_,m₂,fun eq => ne₂ ((replace_at G r u i g₂).symm.trans (eq.trans h.symm))⟩
    exact ⟨_,m₁,fun eq => h ((replace_at G r u i g₁).symm.trans eq)⟩

end Fibre
variable {vs : List V} {n : Nat} {p : List E} {x : {y : V // y ≠ r}}
variable {e f : {d : E // G.head d = x.val}} {Q : List (ParentMap G r)} {Y q : ParentMap G r}
namespace FailureSplit
variable (B : FailureSplit G r vs n p x e f Q Y q)
include B

theorem blocked_triangle (i : Head) (ix : i ≠ x) (rich : Rich G r i) (use : TailUsable G r x f i)
    (X : Tree) (s : Seam G r x e f X) :
    ∃ T w, Fibre G r x f T ∧ Fibre G r x f w ∧ T i ≠ w i ∧
      ¬RowBypass G r x f T Y w ∧ ¬RowBypass G r x f T X w := by
  obtain ⟨K,cl,valid,other⟩ := rich_clique G r ix (a := Y) ⟨B.valid_first G r,B.first⟩ rich use
  have hit : ∀ t, K t → ∃ l, Frontier.Trip (RowEdge G r x f) Y t l := by
    intro t h
    obtain ⟨l,hd,tl,adj,m⟩ := row_walk_exists G r vs B.fail.nd B.fail.cover x f Y t
      (B.valid_first G r) (valid t h).1 B.first (valid t h).2
    exact ⟨l,fibre_trip G r ⟨hd,tl,adj⟩ m⟩
  obtain ⟨z,k,_⟩ := other (Y i)
  obtain ⟨l,hl⟩ := hit z k
  have sym : ∀ a b, RowEdge G r x f a b → RowEdge G r x f b a :=
    fun _ _ h => ⟨h.2.1,h.1,exchange_symm G r h.2.2⟩
  rcases Gate.triangle_alternative sym cl (B.seam_different G r X s) ⟨z,l,k,hl⟩ with
    ⟨p,tp,np,even⟩ | ⟨T,sep⟩
  · obtain ⟨tp,m⟩ := fibre_unpack G r ⟨B.valid_first G r,B.first⟩ tp
    exact (B.no_even G r X s p tp np m even).elim
  obtain ⟨w,kw,ne⟩ := other (T i)
  have c := sep w kw (fun eq => ne (congrFun eq _))
  obtain ⟨p',tp'⟩ := hit w kw
  have tv := (fibre_unpack G r ⟨B.valid_first G r,B.first⟩ tp').2 _ (c.1 _ tp')
  refine ⟨T,w,tv,valid w kw,Ne.symm ne,?_,?_⟩
  · rintro ⟨w,hd,tl,ad,m⟩
    have h := c.1 w (fibre_trip G r ⟨hd,tl,ad⟩ (fun a ha => ⟨(m _ ha).1,(m _ ha).2.1⟩))
    exact (m T h).2.2 rfl
  · rintro ⟨w,hd,tl,ad,m⟩
    have h := c.2 w (fibre_trip G r ⟨hd,tl,ad⟩ (fun a ha => ⟨(m _ ha).1,(m _ ha).2.1⟩))
    exact (m T h).2.2 rfl

end FailureSplit
end Knuth

#print axioms Knuth.FailureSplit.blocked_triangle

