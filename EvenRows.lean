import FindChord
set_option autoImplicit false
namespace Knuth.Twins
open Frontier
universe u
variable {A : Type u}

theorem separated_even [DecidableEq A]
    (R : A → A → Prop) (sym : ∀ x y, R x y → R y x) (r : A → Bool)
    (L B tail : List A) (Y X T Z first : A)
    (sh : (L ++ [T]).head? = some Y) (xm : X ∈ L ++ [T])
    (sr : ∀ y ∈ L ++ [T] ++ B, r y = true)
    (th : tail.head? = some first) (sf : r first = false) (tz : tail.getLast? = some Z)
    (adj : Adjacent R (L ++ [T] ++ B ++ tail)) (nd : (L ++ [T] ++ B ++ tail).Nodup)
    (sep : ∀ v, v = Z ∨ v ∈ B → ∀ l, Trip R Y v l →
      (∀ y ∈ l, y ∈ L ++ [T] ++ B ++ tail ∧ r y = true) → T ∈ l)
    (path : List A) (p : Trip R Y X path) (pn : path.Nodup)
    (m : ∀ y ∈ path, y ∈ L ++ [T] ++ B ++ tail ∧ r y = true)
    (even : ∃ k, path.length = k+k+1)
    (walk : List A) (w : Trip R Z Y walk)
    (wm : ∀ a ∈ walk, a ∈ L ++ [T] ++ B ++ tail ∧ r a = true) :
    Spliced R r (L ++ [T] ++ B ++ tail) (true,Y) (false,X) := by
  classical
  have ext := sep Z (Or.inl rfl)
  have pres : ∀ y ∈ L ++ [T], r y = true := fun y h => sr _ (List.mem_append_left _ h)
  have ad := adj
  have n := nd
  rw [List.append_assoc (L ++ [T]) B tail] at ad n wm ext
  obtain ⟨v,hv,mv⟩ := reached_separator R sym r L (B ++ tail) T Y Z sh pres
    (adjacent_append_parts _ _ ad).1 (List.pairwise_append.mp n).1 ext walk w wm
  have sa : Adjacent R (T::(B ++ tail)) := by
    rw [List.append_assoc] at ad; exact (adjacent_append_parts L _ ad).2.1
  have ns : (T::(B ++ tail)).Nodup := by
    rw [List.append_assoc] at n; exact (List.pairwise_append.mp n).2.1
  obtain ⟨runs,ft,alt,good⟩ := split_runs r tail
  subst tail
  have good' : ∀ c ∈ (true,T::B)::runs, c.2 ≠ [] ∧ ∀ y ∈ c.2, r y = c.1 := by
    intro c h
    rcases List.mem_cons.mp h with e | h
    · subst c
      refine ⟨by simp,fun y hy => sr _ ?_⟩
      rw [List.append_assoc];exact List.mem_append_right _ hy
    · exact good _ h
  have alt' : Adjacent Ne (((true,T::B)::runs).map Prod.fst) := by
    refine adjacent_append [true] (runs.map Prod.fst) (by trivial) alt ?_
    intro a b ha hb
    have ea : true = a := Option.some.inj ha
    have eb := Option.some.inj ((first_sign good th).symm.trans hb)
    subst a;subst b;rw [sf];decide
  obtain ⟨route,vr⟩ := route_around R sym r ((true,T::B)::runs) good' sa ns Z T v hv mv
  obtain ⟨nb,clear⟩ := sound_path R sym r L B _ runs Y X T Z sh xm sr adj nd rfl good
    route vr sep path p pn m
  by_cases exc : ∃ y ∈ path, y ∈ runs.flatMap Prod.snd
  · have sy : Y ∈ L ++ [T] := List.mem_reverse.mp (List.mem_of_getLast? (by rw [List.getLast?_reverse,sh]))
    obtain ⟨u,d,D,P,Q,U,V,pp,qq,np,nq,apart,ur,ok,por,clean,dm,doff,dout,um,vm,pu,qv⟩ :=
      compress_chord R sym r (L ++ [T]) B path route runs Y X sy xm sr good adj nd p pn m exc nb clear
    exact physical_chord R sym r L B _ runs Y X T Z sh sr adj nd tz rfl good' alt' route vr
      u d D P Q U V pp qq np nq apart ur ok por clean dm doff dout um vm pu qv
  · have inside : ∀ y ∈ path, y ∈ L ++ [T] := by
      intro y hy
      exact (List.mem_append.mp ((List.mem_append.mp (m y hy).1).resolve_right
        (fun a => exc ⟨y,hy,a⟩))).resolve_right (nb _ hy)
    have hz : (T::(B ++ runs.flatMap Prod.snd)).getLast? = some Z := by
      change ((T::B) ++ runs.flatMap Prod.snd).getLast? = some Z
      rw [List.getLast?_append,tz];rfl
    obtain ⟨l,lh,lt,la,ln,lm⟩ := parity_splice_interior_separator R sym r
      (L ++ [T]) (B ++ runs.flatMap Prod.snd) path v Y X T Z sh List.getLast?_concat ad n pres
      p.start p.finish p.adj pn inside even hz hv.start hv.finish hv.adj mv
    rw [List.append_assoc (L ++ [T]) B]
    exact ⟨l,⟨lh,lt,la⟩,ln,lm⟩

/-- Fixed-start even-path splicing, including arbitrary outer chords.
    The parity route must be simple. In contrast, the auxiliary route
    from the final row to Y may repeat vertices and runs arbitrarily. -/
theorem even_row_splice [DecidableEq A]
    (R : A → A → Prop) (sym : ∀ x y, R x y → R y x) (r : A → Bool)
    (S D : List A) (Y X Z : A)
    (sh : S.head? = some Y) (sx : X ∈ S)
    (sr : ∀ y ∈ S, r y = true)
    (first : D = [] ∨ ∃ a, D.head? = some a ∧ r a = false)
    (tz : (S ++ D).getLast? = some Z)
    (adj : Adjacent R (S ++ D)) (nd : (S ++ D).Nodup)
    (path : List A) (p : Trip R Y X path) (pn : path.Nodup)
    (m : ∀ y ∈ path, y ∈ S ++ D ∧ r y = true)
    (even : ∃ k, path.length = k+k+1)
    (walk : List A) (w : Trip R Z Y walk)
    (wm : ∀ a ∈ walk, a ∈ S ++ D ∧ r a = true) :
    Spliced R r (S ++ D) (true,Y) (false,X) := by
  have zr := (wm _ w.first).2
  rcases first with e | ⟨a,h,s⟩
  · subst D
    obtain ⟨l,lh,lt,la,ln,lm⟩ := parity_splice_interior_separator R sym r
      S [] path [Z] Y X Z Z sh (by simpa using tz) adj nd sr p.start p.finish p.adj pn
      (fun y h => by simpa using (m _ h).1) even rfl rfl rfl (by trivial)
      (fun y h => ⟨h,(List.mem_singleton.mp h).symm ▸ zr⟩)
    exact ⟨l,⟨lh,lt,la⟩,ln,lm⟩
  by_cases xy : X = Y
  · subst X
    obtain ⟨l,b,lh,lt,la,ln,lm,e⟩ := row_walk_splice R sym r (S ++ D) walk Y Z Y
      (by rw [List.head?_append,sh];rfl) tz adj nd w.start w.finish w.adj wm true
    have h := e rfl
    subst b
    exact ⟨l,⟨lh,lt,la⟩,ln,lm⟩
  have dt := last_nonempty tz h
  rcases splice_or_separator_all R sym r S D Y X a Z sh sx xy sr h s dt zr adj nd
    with win | ⟨T,L,B,e,xm,_,sep⟩
  · exact win true false
  subst S
  have pre : (L ++ [T]).head? = some Y := by simpa [List.head?_append] using sh
  exact separated_even R sym r L B D Y X T Z a pre xm sr h s dt adj nd sep path p pn m even walk w wm

#print axioms even_row_splice
end Knuth.Twins

