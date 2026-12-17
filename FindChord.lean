import RowsApart
set_option autoImplicit false
namespace Knuth.Twins
open Frontier
universe u
variable {A : Type u}

theorem chord_ends
    (R : A → A → Prop) (sym : ∀ x y, R x y → R y x) (r : A → Bool)
    (S path : List A) (runs : List (Bool × List A)) (Y X : A)
    (sy : Y ∈ S) (sx : X ∈ S)
    (good : ∀ c ∈ runs, c.2 ≠ [] ∧ ∀ y ∈ c.2, r y = c.1)
    (nd : (S ++ runs.flatMap Prod.snd).Nodup)
    (tr : Trip R Y X path) (pn : path.Nodup)
    (pm : ∀ y ∈ path, y ∈ S ++ runs.flatMap Prod.snd ∧ r y = true)
    (exc : ∃ y ∈ path, y ∈ runs.flatMap Prod.snd) :
    ∃ p q D P Q U V,
      Trip R Y P p ∧ Trip R X Q q ∧ p.Nodup ∧ Apart p q ∧
      (∀ y ∈ p, y ∈ S) ∧
      (∀ y ∈ p ++ q, y ∈ path) ∧
      (true,D) ∈ runs ∧ Apart q D ∧ U ∈ D ∧ V ∈ D ∧
      U ∈ path ∧ R P U ∧ R Q V := by
  obtain ⟨p,U,t,e,m,off⟩ := first_hit path (fun y => y ∈ runs.flatMap Prod.snd) exc
  subst path
  have sub : ∀ y ∈ p, y ∈ S := fun y h =>
    (List.mem_append.mp (pm _ (List.mem_append_left _ h)).1).resolve_right (off _ h)
  have sep := (List.pairwise_append.mp nd).2.2
  have ne : p ≠ [] := by
    intro nil;subst p
    have eq : U = Y := Option.some.inj tr.start
    exact sep Y sy U m eq.symm
  obtain ⟨P,pt⟩ := Option.ne_none_iff_exists'.mp (show p.getLast? ≠ none from fun e =>
    ne (List.getLast?_eq_none_iff.mp e))
  have ph : p.head? = some Y := by
    cases p with
    | nil => contradiction
    | cons _ _ => exact tr.start
  have a := adjacent_append_parts _ _ tr.adj
  obtain ⟨c,cm,um⟩ := List.mem_flatMap.mp m
  have uh : U ∈ p ++ U::t := List.mem_append_right _ List.mem_cons_self
  have h := ((good _ cm).2 _ um).symm.trans (pm _ uh).2
  have d : (true,c.2) ∈ runs := by simpa [← h] using cm
  have out : X ∉ c.2 := fun x => sep _ sx _ (List.mem_flatMap.mpr ⟨_,cm,x⟩) rfl
  have back := reverse_trip sym (suffix_trip tr)
  obtain ⟨Q,V,q,qp,mq,no,qv,vm⟩ := first_bridge R r (U::t) c.2 X U um out _ back
    (fun y hy => ⟨List.mem_reverse.mp hy,(pm _ (List.mem_append_right _ (List.mem_reverse.mp hy))).2⟩)
  have np := List.pairwise_append.mp pn
  refine ⟨p,q,c.2,P,Q,U,V,⟨ph,pt,a.1⟩,qp,np.1,?_,sub,?_,d,no,um,vm,uh,
    a.2.2 _ _ pt rfl,qv⟩
  · intro y py qy; exact np.2.2 _ py _ (mq _ qy).1 rfl
  · intro y hy;exact (List.mem_append.mp hy).elim (List.mem_append_left _)
      (fun x => List.mem_append_right _ (mq _ x).1)

theorem compress_chord
    (R : A → A → Prop) (sym : ∀ x y, R x y → R y x) (r : A → Bool)
    (L B path route : List A) (runs : List (Bool × List A)) (Y X : A)
    (sy : Y ∈ L) (sx : X ∈ L) (sr : ∀ y ∈ L ++ B, r y = true)
    (good : ∀ c ∈ runs, c.2 ≠ [] ∧ ∀ y ∈ c.2, r y = c.1)
    (ad : Adjacent R (L ++ B ++ runs.flatMap Prod.snd))
    (nd : (L ++ B ++ runs.flatMap Prod.snd).Nodup)
    (tr : Trip R Y X path) (pn : path.Nodup)
    (pm : ∀ y ∈ path, y ∈ L ++ B ++ runs.flatMap Prod.snd ∧ r y = true)
    (exc : ∃ y ∈ path, y ∈ runs.flatMap Prod.snd)
    (nb : ∀ y ∈ path, y ∉ B)
    (clear : ∀ D, (true,D) ∈ runs → Apart path D ∨ Apart route D) :
    ∃ p q D P Q U V,
      Trip R Y P p ∧ Trip R X Q q ∧ p.Nodup ∧ q.Nodup ∧ Apart p q ∧
      (∀ y ∈ p ++ q, r y = true) ∧ (∀ y ∈ p ++ q, y ∈ L ∨ y ∈ runs.flatMap Prod.snd) ∧
      Portions p q runs ∧ (∀ D, (true,D) ∈ runs → Apart (p ++ q) D ∨ Apart route D) ∧
      (true,D) ∈ runs ∧ Apart route D ∧ Apart (p ++ q) D ∧
      U ∈ D ∧ V ∈ D ∧ R P U ∧ R Q V := by
  classical
  let S := L ++ B
  obtain ⟨p,q,D,P,Q,U,V,pp,qq,np,ap,ps,inc,dm,qd,um,vm,up,pu,qv⟩ :=
    chord_ends R sym r S path runs Y X (List.mem_append_left _ sy) (List.mem_append_left _ sx)
      good nd tr pn pm exc
  have cov := atoms_cover S runs
  have wm : ∀ y ∈ q, y ∈ (atoms S runs).flatMap Prod.snd ∧ r y = true := by
    rw [cov]
    exact fun y h => pm _ (inc _ (List.mem_append_right _ h))
  obtain ⟨d,h,t,a,n,m,s,por⟩ := align_portions R sym r (atoms S runs) q X Q
    (atoms_rows r S runs sr good) (cov.symm ▸ ad) (cov.symm ▸ nd) qq.start qq.finish qq.adj wm
  rw [cov] at m
  have inS : ∀ y ∈ d, y ∈ S → y ∈ q := by
    intro y hy k
    apply Classical.byContradiction
    intro no
    have u : (true,[y]) ∈ atoms S runs :=
      List.mem_append_left _ (List.mem_map.mpr ⟨y,k,rfl⟩)
    exact s [y] u (fun x hx h => no ((List.mem_singleton.mp h) ▸ hx)) y hy List.mem_cons_self
  have nu := (List.pairwise_append.mp nd).2.2
  have po : ∀ E, (true,E) ∈ runs → Apart p E := by
    intro E em y h k
    exact nu _ (ps _ h) _ (List.mem_flatMap.mpr ⟨_,em,k⟩) rfl
  have support : ∀ E, (true,E) ∈ runs → Apart q E → Apart (p ++ d) E := by
    intro E em no y h
    exact (List.mem_append.mp h).elim (po E em y) (s E (List.mem_append_right _ em) no y)
  have z : ∀ y ∈ p ++ d, y ∈ S ++ runs.flatMap Prod.snd ∧ r y = true := by
    intro y h
    exact (List.mem_append.mp h).elim (fun j => pm _ (inc _ (List.mem_append_left _ j))) (m _)
  refine ⟨p,d,D,P,Q,U,V,pp,⟨h,t,a⟩,np,n,?_,fun y h => (z _ h).2,?_,?_,?_,dm,
    (clear D dm).resolve_left (fun k => k _ up um),support D dm qd,um,vm,pu,qv⟩
  · intro y h k;exact ap _ h (inS _ k (ps _ h))
  · intro y h
    rcases List.mem_append.mp (z _ h).1 with left | right
    · have m : y ∈ p ++ q := (List.mem_append.mp h).imp id (fun a => inS _ a left) |>.elim
        (List.mem_append_left _) (List.mem_append_right _)
      exact Or.inl ((List.mem_append.mp left).resolve_right (nb _ (inc _ m)))
    · exact Or.inr right
  · intro E em
    obtain ⟨v,i,k,b⟩ := por E (List.mem_append_right _ em)
    refine ⟨v,i,?_,?_⟩
    · intro y h
      rw [List.mem_append,or_iff_right ((po E em).symm y h)]
      simpa using k y h
    · rcases b with ⟨l,r,e⟩ | r
      · exact Or.inl ⟨p,[],by simp [show v = [] from (List.append_eq_nil_iff.mp
          (List.append_eq_nil_iff.mp e.symm).1).2]⟩
      · exact Or.inr r
  · intro E em
    exact (clear E em).imp
      (fun k => support _ em (fun y h => k _ (inc _ (List.mem_append_right _ h)))) id

#print axioms compress_chord
end Knuth.Twins

