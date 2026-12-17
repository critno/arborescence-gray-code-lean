import CircleGate
import CircleTools
set_option autoImplicit false
namespace Knuth.Circle
open Reference
variable {V E : Type} (G : Digraph V E) (r : V)
local notation "Head" => {y : V // y ≠ r}
local notation "Tree" => ParentMap G r

variable [DecidableEq V] [DecidableEq E]
variable {x i : {y : V // y ≠ r}} {f : {d : E // G.head d = x.val}}
variable {a b : ParentMap G r}

def Many (i : Head) : Prop :=
  ∀ a b : {d : E // G.head d = i.val}, ∃ t, Valid G r t ∧ t i ≠ a ∧ t i ≠ b

def FibreMany (x : Head) (f : {d : E // G.head d = x.val}) (i : Head) : Prop :=
  ∀ a b : {d : E // G.head d = i.val}, ∃ t, Fibre G r x f t ∧ t i ≠ a ∧ t i ≠ b

omit [DecidableEq E] in
theorem many_clique (ix : i ≠ x) (live : Fibre G r x f a)
    (rich : FibreMany G r x f i) :
    ∃ K, Gate.Clique (RowEdge G r x f) K ∧
      (∀ t, K t → Fibre G r x f t) ∧ (∀ t, ∃ w, K w ∧ w i ≠ t) := by
  let g₁ := a i
  obtain ⟨b,fb,ne₂,_⟩ := rich g₁ g₁
  let g₂ := b i
  obtain ⟨c,fc,ne₃,ne₄⟩ := rich g₁ g₂
  let g₃ := c i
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
    · rw [e]
      exact au _ (Or.inl (ad _ (Or.inr (own_avoid G r b fb.1 i))))
    · rw [e]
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


omit [DecidableEq E] in
theorem force_path (p : Tree) (on : Below G r p r x.val) (off : ¬Below G r p r i.val)
    (many : Many G r i) : FibreMany G r x (p x) i := by
  classical
  intro u v
  obtain ⟨t,vt,nu,nv⟩ := many u v
  let b : Tree := fun j => if Below G r p r j.val then p j else t j
  have keep : ∀ z, Below G r p r z → Reach G r b z := by
    intro z h
    induction h with
    | refl => exact .root
    | step k h ih => exact .step k (by simp only [b,if_pos (Below.step k h)]; exact ih)
  have vb : Valid G r b := by
    apply (valid_iff_reach G r b).mpr
    intro z
    have h := (valid_iff_reach G r t).mp vt z
    induction h with
    | root => exact .root
    | step k _ ih =>
      by_cases d : Below G r p r k.val
      · exact keep k.val d
      · exact .step k (by simp only [b,if_neg d]; exact ih)
  exact ⟨b,⟨vb,by simp [b,on]⟩,by simpa only [b,if_neg off] using nu,
    by simpa only [b,if_neg off] using nv⟩

theorem lock_or_path (vs : List V) (nd : vs.Nodup) (cov : ∀ y, y ∈ vs)
    (bit : Bool) (i : Head) (ix : i ≠ x) (rich : FibreMany G r x f i)
    (Y X : Tree) (vy : Fibre G r x f Y) (vx : Fibre G r x f X) :
    Gate.Parity (RowEdge G r x f) Y X bit ∨
      ∀ j : Head, Below G r X j.val i.val → X j = Y j := by
  by_cases xy : X = Y
  · exact Or.inr (by rw [xy]; exact fun _ _ => rfl)
  obtain ⟨K,cl,valid,other⟩ := many_clique G r ix vy rich
  have hit : ∀ t, K t → ∃ l, Frontier.Trip (RowEdge G r x f) Y t l := by
    intro t h
    obtain ⟨l,hd,tl,adj,m⟩ := row_walk_exists G r vs nd cov x f Y t
      vy.1 (valid t h).1 vy.2 (valid t h).2
    exact ⟨l,fibre_trip G r ⟨hd,tl,adj⟩ m⟩
  obtain ⟨z,k,_⟩ := other (Y i)
  obtain ⟨l,hl⟩ := hit z k
  have sym : ∀ a b, RowEdge G r x f a b → RowEdge G r x f b a :=
    fun _ _ h => ⟨h.2.1,h.1,exchange_symm G r h.2.2⟩
  rcases Gate.triangle_parity bit sym cl xy ⟨z,l,k,hl⟩ with
    path | ⟨T,sep⟩
  · exact Or.inl path
  obtain ⟨w,kw,ne⟩ := other (T i)
  have c := sep w kw (fun eq => ne (congrFun eq _))
  obtain ⟨p',tp'⟩ := hit w kw
  have tv := (fibre_unpack G r vy tp').2 _ (c.1 _ tp')
  have y : Across G r x f T Y w := by
    refine ⟨tv,vy,valid w kw,?_⟩
    rintro ⟨w,hd,tl,ad,m⟩
    have h := c.1 w (fibre_trip G r ⟨hd,tl,ad⟩ (fun a ha => ⟨(m _ ha).1,(m _ ha).2.1⟩))
    exact (m T h).2.2 rfl
  have x' : Across G r x f T X w := by
    refine ⟨tv,vx,valid w kw,?_⟩
    rintro ⟨w,hd,tl,ad,m⟩
    have h := c.2 w (fibre_trip G r ⟨hd,tl,ad⟩ (fun a ha => ⟨(m _ ha).1,(m _ ha).2.1⟩))
    exact (m T h).2.2 rfl


  obtain ⟨l,t,sel,_⟩ := selected_root_path G r T tv.1 i.val
  have ykeep := y.preserved G r vs nd cov i (Ne.symm ne) t sel
  have xkeep := x'.preserved G r vs nd cov i (Ne.symm ne) t sel
  exact Or.inr (fun j u => selected_agrees G r xkeep ykeep j (on_selected_walk G r X j t xkeep u))
end Knuth.Circle
#print axioms Knuth.Circle.lock_or_path

