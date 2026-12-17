import ExposeRung
set_option autoImplicit false
namespace Knuth.Twins
open Frontier
universe u
variable {A : Type u} {R : A → A → Prop} {x y z : A} {p q : List A}

theorem join_trip (a : Trip R x y p) (b : Trip R y z q) :
    ∃ l, Trip R x z l ∧ ∀ t ∈ l, t ∈ p ∨ t ∈ q := by
  obtain ⟨pre,he⟩ := List.getLast?_eq_some_iff.mp a.finish
  subst p
  refine ⟨_,redirect (r := []) a b,?_⟩
  intro u hu
  exact (List.mem_append.mp hu).imp (List.mem_append_left _) id

theorem bypass_avoids
    (R : A → A → Prop) (sym : ∀ x y, R x y → R y x) (r : A → Bool)
    (S tail region : List A) (X Y N Z T : A)
    (sx : X ∈ S) (sy : Y ∈ S) (sr : ∀ y ∈ S, r y = true) (ad : Adjacent R S)
    (t : T ∈ S) (ty : T ≠ Y)
    (sep : ∀ l, Trip R Y Z l → (∀ y ∈ l, y ∈ S ++ tail ∧ r y = true) → T ∈ l)
    (inc : ∀ y ∈ region, y ∈ tail) (ext : Apart tail S)
    (rr : ∀ y ∈ region, r y = true) (ar : Adjacent R region)
    (n : N ∈ region) (yn : R Y N)
    (walk : List A) (w : Trip R Z Y walk) (wm : ∀ a ∈ walk, a ∈ S ++ tail ∧ r a = true) :
    ∃ v, Trip R Z X v ∧ (∀ a ∈ v, a ∈ S ++ tail ∧ r a = true) ∧ Apart v region := by
  obtain ⟨pre,a,post,e,am,fresh⟩ := first_hit walk (fun y => y ∈ S) ⟨Y,w.last,sy⟩
  subst walk
  obtain ⟨c,i,ch,ct⟩ := interval_between S a X am sx
  have leg : Trip R a X c := ⟨ch,ct,interval_adjacent sym i ad⟩
  refine ⟨_,redirect w leg,?_,?_⟩
  · intro y hy
    rcases List.mem_append.mp hy with m | m
    · exact wm y (List.mem_append_left _ m)
    · exact ⟨List.mem_append_left _ (interval_mem i m),sr _ (interval_mem i m)⟩
  · intro y hy m
    rcases List.mem_append.mp hy with h | h
    · obtain ⟨l,d,eq⟩ := split_point y pre h
      have leg1 : Trip R Z y (l ++ [y]) := by
        apply prefix_trip (r := d ++ a::post) (y := Y)
        simpa only [eq,List.append_assoc,List.cons_append] using w
      have inc1 : ∀ z ∈ l ++ [y], z ∈ pre := by
        intro z hz
        rw [eq]
        rcases List.mem_append.mp hz with k | k
        · exact List.mem_append_left _ k
        · exact List.mem_append_right _ (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp k)))
      obtain ⟨v,iv,vh,vt⟩ := interval_between region y N m n
      have leg2 : Trip R y N v := ⟨vh,vt,interval_adjacent sym iv ar⟩
      have leg3 : Trip R N Y [N,Y] := ⟨rfl,rfl,⟨sym _ _ yn,trivial⟩⟩
      obtain ⟨g,gh,gm⟩ := join_trip leg1 leg2
      obtain ⟨k,kh,km⟩ := join_trip gh leg3
      have subset : ∀ z ∈ k, (z ∈ S ++ tail ∧ r z = true) ∧ T ≠ z := by
        intro z hz
        have known : ∀ u ∈ region, (u ∈ S ++ tail ∧ r u = true) ∧ T ≠ u := by
          intro u hu
          exact ⟨⟨List.mem_append_right _ (inc _ hu),rr _ hu⟩,
            fun ee => ext _ (inc _ hu) (ee ▸ t)⟩
        rcases km z hz with ez | ez
        · rcases gm z ez with z1 | z2
          · have az := inc1 z z1
            exact ⟨wm z (List.mem_append_left _ az),fun he => fresh z az (he ▸ t)⟩
          · exact known _ (interval_mem iv z2)
        · rcases List.mem_cons.mp ez with e | e
          · subst z;exact known N n
          · have zy := List.mem_singleton.mp e
            subst z;exact ⟨⟨List.mem_append_left _ sy,sr _ sy⟩,ty⟩
      have bad := sep k.reverse (reverse_trip sym kh)
        (fun z hz => (subset z (List.mem_reverse.mp hz)).1)
      exact (subset T (List.mem_reverse.mp bad)).2 rfl
    · exact ext y (inc _ m) (interval_mem i h)

theorem outside_neighbor [DecidableEq A]
    (R : A → A → Prop) (sym : ∀ x y, R x y → R y x) (r : A → Bool)
    (S tail : List A) (Y X first Z T N : A)
    (sh : S.head? = some Y) (sx : X ∈ S)
    (sr : ∀ y ∈ S, r y = true)
    (th : tail.head? = some first) (sf : r first = false)
    (tz : tail.getLast? = some Z)
    (adj : Adjacent R (S ++ tail)) (nd : (S ++ tail).Nodup)
    (t : T ∈ S) (ty : T ≠ Y)
    (sep : ∀ l, Trip R Y Z l → (∀ y ∈ l, y ∈ S ++ tail ∧ r y = true) → T ∈ l)
    (nr : r N = true) (nt : N ∈ tail) (yn : R Y N)
    (walk : List A) (w : Trip R Z Y walk) (wm : ∀ a ∈ walk, a ∈ S ++ tail ∧ r a = true) :
    Spliced R r (S ++ tail) (true,Y) (false,X) ∨ Spliced R r (S ++ tail) (true,N) (false,X) := by
  have sy : Y ∈ S := List.mem_reverse.mp (List.mem_of_getLast? (by simpa using sh))
  have sne : S ≠ [] := by intro h;rw [h] at sh;cases sh
  obtain ⟨runs,e,alt,good⟩ := split_runs r tail
  subst tail
  obtain ⟨k,hk,km⟩ := List.mem_flatMap.mp nt
  have flag : k.1 = true := ((good k hk).2 N km).symm.trans nr
  have inc : ∀ y ∈ k.2, y ∈ runs.flatMap Prod.snd :=
    fun y hy => List.mem_flatMap.mpr ⟨k,hk,hy⟩
  have ext : Apart (runs.flatMap Prod.snd) S := fun y h m => (List.pairwise_append.mp nd).2.2 y m y h rfl
  have an := adjacent_append_parts _ _ adj
  have kn := block_properties runs Prod.snd R (List.pairwise_append.mp nd).2.1 an.2.1 k hk
  obtain ⟨v,vh,vm,vo⟩ := bypass_avoids R sym r S _ k.2 X Y N Z T sx sy sr an.1 t ty sep inc ext
    (fun y h => ((good k hk).2 y h).trans flag) kn.2 km yn walk w wm
  have alt' : Adjacent Ne (((true,S)::runs).map Prod.fst) := by
    cases runs with
    | nil => cases th
    | cons c runs =>
      have gc := good c List.mem_cons_self
      have cf : c.2.head? = some first := by
        rw [List.flatMap_cons,List.head?_append] at th
        cases h : c.2.head? with
        | none => exact (gc.1 (List.head?_eq_none_iff.mp h)).elim
        | some a => simpa [h] using th
      have fo : r first = c.1 := gc.2 first (List.mem_reverse.mp (List.mem_of_getLast? (by simpa using cf)))
      exact ⟨fun e => Bool.false_ne_true (sf.symm.trans (fo.trans e.symm)),alt⟩
  have good' : ∀ c ∈ (true,S)::runs, c.2 ≠ [] ∧ ∀ y ∈ c.2, r y = c.1 := by
    intro c hc
    rcases List.mem_cons.mp hc with he | hm
    · subst c;exact ⟨sne,sr⟩
    · exact good _ hm
  have marked : (true,k.2) ∈ (true,S)::runs := List.mem_cons_of_mem _ (by simpa [← flag] using hk)
  have h₁ : (S ++ runs.flatMap Prod.snd).head? = some Y := by rw [List.head?_append,sh];rfl
  have h₂ : (S ++ runs.flatMap Prod.snd).getLast? = some Z := by rw [List.getLast?_append,tz];rfl
  obtain ⟨b,p,q,main,no,mem⟩ := expose_walk R sym r ((true,S)::runs) v Y Z X
    h₁ h₂ adj nd alt' good' vh vm k.2 N marked km vo true true
  cases b with
  | true => exact Or.inl ⟨_,main,no,mem⟩
  | false =>
    obtain ⟨out,tr,n,perm⟩ := rotate_prefix (seg_symm r sym) p q (false,Y) (false,X) (true,N)
      (false,N) main no (Or.inr ⟨yn,fun _ _ => rfl⟩)
    exact Or.inr ⟨out,tr,n,fun a => perm.mem_iff.trans (mem a)⟩

#print axioms outside_neighbor

/-- Multisegment W-neighbor lemma: every other allowable neighbor makes
    a fixed-track splice possible. -/
theorem neighbor_splice [DecidableEq A]
    (R : A → A → Prop) (sym : ∀ x y, R x y → R y x) (isRow : A → Bool)
    (S tail : List A) (Y X first Z : A)
    (sh : S.head? = some Y) (sx : X ∈ S) (xy : X ≠ Y)
    (sr : ∀ y ∈ S, isRow y = true)
    (th : tail.head? = some first) (sf : isRow first = false)
    (tz : tail.getLast? = some Z) (zr : isRow Z = true)
    (adj : Adjacent R (S ++ tail)) (nd : (S ++ tail).Nodup)
    (N : A) (nr : isRow N = true) (nm : N ∈ S ++ tail)
    (ny : N ≠ Y) (nx : N ≠ X) (yn : R Y N)
    (walk : List A) (w : Trip R Z Y walk)
    (wm : ∀ a ∈ walk, a ∈ S ++ tail ∧ isRow a = true) :
    Spliced R isRow (S ++ tail) (true,Y) (false,X) ∨
      Spliced R isRow (S ++ tail) (true,N) (false,X) := by
  rcases splice_or_separator_all R sym isRow S tail Y X first Z sh sx xy sr th sf tz zr adj nd
    with win | ⟨T,left,right,e,m,ty,all⟩
  · exact Or.inl (win true false)
  have sep := all Z (Or.inl rfl)
  rcases List.mem_append.mp nm with n | n
  · subst S
    have earlier : N ∈ left ++ [T] := by
      rcases List.mem_append.mp n with h | h
      · exact h
      · have ty' := all N (Or.inr h) [Y,N] ⟨rfl,rfl,⟨yn,trivial⟩⟩ (by
          intro y hy
          have m : y ∈ left ++ [T] ++ right := by
            rcases List.mem_cons.mp hy with eq | hn
            · subst y
              exact List.mem_reverse.mp (List.mem_of_getLast? (by simpa only [List.getLast?_reverse] using sh))
            · have eq := List.mem_singleton.mp hn;subst y;exact n
          exact ⟨List.mem_append_left _ m,sr y m⟩)
        have eq := List.mem_singleton.mp ((List.mem_cons.mp ty').resolve_left ty)
        subst N
        exact List.mem_append_right _ List.mem_cons_self
    have pre : (left ++ [T]).head? = some Y := by simpa [List.head?_append] using sh
    have pres : ∀ y ∈ left ++ [T], isRow y = true := fun y hy => sr _ (List.mem_append_left _ hy)
    rw [List.append_assoc (left ++ [T]) right tail] at nd adj wm ⊢
    have cz := reached_separator R sym isRow left (right ++ tail) T Y Z pre pres
      (adjacent_append_parts _ _ adj).1 (List.pairwise_append.mp nd).1
      (fun l hl h => sep l hl (by simpa only [List.append_assoc] using h)) walk w wm
    obtain ⟨route,rh,rm⟩ := cz
    have et : (T::(right ++ tail)).getLast? = some Z := by
      change ((T::right) ++ tail).getLast? = some Z
      rw [List.getLast?_append,tz];rfl
    exact inside_neighbor R sym isRow _ _ Y X N T Z pre List.getLast?_concat m earlier xy ny nx yn
      pres adj nd et _ rh rm
  · have tm : T ∈ S := by rw [e];exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
    exact outside_neighbor R sym isRow S tail Y X first Z T N sh sx sr th sf tz adj nd
      tm ty sep nr n yn walk w wm

#print axioms neighbor_splice
end Knuth.Twins

