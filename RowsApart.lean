import PhysicalChord
set_option autoImplicit false
namespace Knuth.Twins
open Frontier
universe u
variable {A : Type u} {R : A → A → Prop} {P : A → Prop}
variable {Y T Z X : A} {U V : List A}

def OnSide (R : A → A → Prop) (P : A → Prop) (Y T x : A) : Prop :=
  ∃ v, Trip R Y x v ∧ T ∉ v ∧ ∀ y ∈ v, P y

theorem OnSide.extend (p : OnSide R P Y T X) (t : Trip R X Z V)
    (off : T ∉ V) (valid : ∀ y ∈ V, P y) : OnSide R P Y T Z := by
  obtain ⟨l,h,n,m⟩ := p
  obtain ⟨v,a,b⟩ := join_trip h t
  exact ⟨v,a,fun hm => (b _ hm).elim n off,fun y hy => (b _ hy).elim (m _) (valid _)⟩

theorem avoid_terminal {x : A} (t : Trip R Z T V) (n : V.Nodup) (m : x ∈ V)
    (ne : T ≠ x) : ∃ v, Trip R Z x v ∧ T ∉ v ∧ ∀ y ∈ v, y ∈ V := by
  obtain ⟨l,h⟩ := List.getLast?_eq_some_iff.mp t.finish
  subst V
  have ml := (List.mem_append.mp m).resolve_right (fun e => ne (List.mem_singleton.mp e).symm)
  obtain ⟨u,k,eq⟩ := split_point x l ml
  have pre : Trip R Z x (u ++ [x]) := by
    apply prefix_trip (r := k ++ [T]) (y := T)
    simpa [eq,List.append_assoc] using t
  have sub : ∀ y ∈ u ++ [x], y ∈ l := by
    intro y hy;rw [eq]
    rcases List.mem_append.mp hy with e | e
    · exact List.mem_append_left _ e
    · exact List.mem_append_right _ (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp e)))
  exact ⟨_,pre,fun h => (List.pairwise_append.mp n).2.2 _ (sub _ h) _ List.mem_cons_self rfl,
    fun y m => List.mem_append_left _ (sub _ m)⟩

theorem path_side (sym : ∀ x y, R x y → R y x)
    (t : Trip R Y X V) (n : V.Nodup) (m : ∀ y ∈ V, P y)
    (side : T ≠ X → OnSide R P Y T X)
    {x : A} (xv : x ∈ V) (ne : T ≠ x) :
    OnSide R P Y T x := by
  obtain ⟨u,v,eq⟩ := split_point x V xv
  subst V
  have pre := prefix_trip t
  have sub : ∀ y ∈ u ++ [x], y ∈ u ++ x::v := by
    intro y hy
    rcases List.mem_append.mp hy with e | e
    · exact List.mem_append_left _ e
    · exact List.mem_append_right _ (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp e)))
  by_cases h : T ∈ u ++ [x]
  · have tt := (List.mem_append.mp h).resolve_right (fun e => ne (List.mem_singleton.mp e))
    have clear : T ∉ x::v := fun e => (List.pairwise_append.mp n).2.2 _ tt _ e rfl
    have back := suffix_trip t
    have nx : T ≠ X := fun e => clear (e.symm ▸ back.last)
    exact (side nx).extend (reverse_trip sym back)
      (fun e => clear (List.mem_reverse.mp e))
      (fun y hy => m y (List.mem_append_right _ (List.mem_reverse.mp hy)))
  · exact ⟨_,pre,h,fun y hy => m y (sub _ hy)⟩

theorem separated_run (sym : ∀ x y, R x y → R y x)
    (sep : ∀ v, Trip R Y Z v → (∀ y ∈ v, P y) → T ∈ v)
    (t : Trip R Z T V) (n : V.Nodup) (m : ∀ y ∈ V, P y)
    (side : ∀ x ∈ U, T ≠ x → OnSide R P Y T x)
    (D : List A) (ad : Adjacent R D) (ok : ∀ y ∈ D, P y) (off : T ∉ D) :
    Apart U D ∨ Apart V D := by
  by_cases h : ∃ x ∈ U, x ∈ D
  · obtain ⟨x,xu,xd⟩ := h
    right
    intro y yv yd
    have h := side x xu (fun e => off (e.symm ▸ xd))
    obtain ⟨leg,i,a,b⟩ := interval_between D x y xd yd
    have tr : Trip R x y leg := ⟨a,b,interval_adjacent sym i ad⟩
    have reach := h.extend tr (fun e => off (interval_mem i e)) (fun _ e => ok _ (interval_mem i e))
    obtain ⟨p,j,k,s⟩ := avoid_terminal t n yv (fun e => off (e.symm ▸ yd))
    obtain ⟨l,lh,ln,lm⟩ := reach.extend (reverse_trip sym j)
      (fun e => k (List.mem_reverse.mp e))
      (fun _ e => m _ (s _ (List.mem_reverse.mp e)))
    exact ln (sep l lh lm)
  · exact Or.inl (fun x xu xd => h ⟨x,xu,xd⟩)

theorem sound_path (R : A → A → Prop) (sym : ∀ x y, R x y → R y x) (r : A → Bool)
    (L B tail : List A) (runs : List (Bool × List A)) (Y X T Z : A)
    (sh : (L ++ [T]).head? = some Y) (xm : X ∈ L ++ [T])
    (sr : ∀ y ∈ L ++ [T] ++ B, r y = true)
    (adj : Adjacent R (L ++ [T] ++ B ++ tail)) (nd : (L ++ [T] ++ B ++ tail).Nodup)
    (ft : runs.flatMap Prod.snd = tail)
    (good : ∀ c ∈ runs, c.2 ≠ [] ∧ ∀ y ∈ c.2, r y = c.1)
    (route : List A) (vp : RouteAround R r ((true,T::B)::runs) Z T route)
    (sep : ∀ v, v = Z ∨ v ∈ B → ∀ l, Trip R Y v l →
      (∀ y ∈ l, y ∈ L ++ [T] ++ B ++ tail ∧ r y = true) → T ∈ l)
    (path : List A) (p : Trip R Y X path) (pn : path.Nodup)
    (m : ∀ y ∈ path, y ∈ L ++ [T] ++ B ++ tail ∧ r y = true) :
    (∀ y ∈ path, y ∉ B) ∧
    ∀ D, (true,D) ∈ runs → Apart path D ∨ Apart route D := by
  subst tail
  let tail := runs.flatMap Prod.snd
  let Q := L ++ [T] ++ B ++ tail
  let P := fun y => y ∈ Q ∧ r y = true
  have use : T ≠ X → OnSide R P Y T X := by
    intro ne
    have x := (List.mem_append.mp xm).resolve_right (fun e => ne (List.mem_singleton.mp e).symm)
    have lh : L.head? = some Y := by
      cases L with
      | nil => cases x
      | cons _ _ => exact sh
    have ly : Y ∈ L := List.mem_reverse.mp (List.mem_of_getLast? (by rw [List.getLast?_reverse,lh]))
    obtain ⟨v,i,a,b⟩ := interval_between L Y X ly x
    have al := (adjacent_append_parts L _ (adjacent_append_parts _ _ (adjacent_append_parts _ _ adj).1).1).1
    have nl := (List.pairwise_append.mp (List.pairwise_append.mp (List.pairwise_append.mp nd).1).1)
    refine ⟨v,⟨a,b,interval_adjacent sym i al⟩,
      fun e => nl.2.2 _ (interval_mem i e) _ List.mem_cons_self rfl,?_⟩
    intro y hy
    have e := List.mem_append_left B (List.mem_append_left [T] (interval_mem i hy))
    exact ⟨List.mem_append_left tail e,sr _ e⟩
  have side : ∀ x ∈ path, T ≠ x → OnSide R P Y T x := fun x h n => path_side sym p pn m use h n
  have nq := List.pairwise_append.mp nd
  have ti : T ∈ L ++ [T] := List.mem_append_right _ List.mem_cons_self
  have rt := vp.1
  have rn := vp.2.1
  have rm : ∀ y ∈ route, P y := by
    intro y hy
    obtain ⟨a,b⟩ := vp.2.2.1 y hy
    have eq : Q = L ++ ((true,T::B)::runs).flatMap Prod.snd := by
      simp [Q,tail,List.append_assoc]
    exact ⟨by rw [eq];exact List.mem_append_right _ a,b⟩
  constructor
  · intro y h u
    have ne := (List.pairwise_append.mp nq.1).2.2 T ti y u
    obtain ⟨v,a,n,j⟩ := side _ h ne
    exact n (sep y (Or.inr u) _ a j)
  · intro D d
    have ad := (block_properties runs Prod.snd R nq.2.1 (adjacent_append_parts _ _ adj).2.1 _ d).2
    refine separated_run sym (sep Z (Or.inl rfl)) rt rn rm side D ad ?_ ?_
    · intro y h; exact ⟨List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,d,h⟩),(good _ d).2 _ h⟩
    · exact fun h => nq.2.2 T (List.mem_append_left _ ti) _ (List.mem_flatMap.mpr ⟨_,d,h⟩) rfl

#print axioms sound_path
end Knuth.Twins

