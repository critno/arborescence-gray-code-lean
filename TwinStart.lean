import TwinAlternative
import InteriorSeam
set_option autoImplicit false
namespace Knuth.Twins
open Frontier
universe u
variable {A : Type u} {R : A → A → Prop} {x y : A} {p : List A}

theorem reverse_trip (sym : ∀ a b, R a b → R b a) (h : Trip R x y p) :
    Trip R y x p.reverse :=
  ⟨by rw [List.head?_reverse,h.finish],by rw [List.getLast?_reverse,h.start],
   adjacent_reverse sym _ h.adj⟩

theorem reached_separator
    (R : A → A → Prop) (sym : ∀ x y, R x y → R y x) (isRow : A → Bool)
    (left tail : List A) (T Y Z : A)
    (sh : (left ++ [T]).head? = some Y)
    (sr : ∀ y ∈ left ++ [T], isRow y = true)
    (adj : Adjacent R (left ++ [T])) (nd : (left ++ [T]).Nodup)
    (sep : ∀ l, Trip R Y Z l →
      (∀ y ∈ l, y ∈ (left ++ [T]) ++ tail ∧ isRow y = true) → T ∈ l)
    (walk : List A) (w : Trip R Z Y walk)
    (wm : ∀ a ∈ walk, a ∈ (left ++ [T]) ++ tail ∧ isRow a = true) :
    ∃ path, Trip R Z T path ∧ ∀ a ∈ path, a ∈ T::tail ∧ isRow a = true := by
  have base : Trip R Y T (left ++ [T]) := ⟨sh,List.getLast?_concat,adj⟩
  obtain ⟨u,a,v,e,am,off⟩ := first_hit walk (fun y => y ∈ left ++ [T])
    ⟨Y,w.last,base.first⟩
  subst walk
  have suffix : ∀ z ∈ u, z ∈ tail ∧ isRow z = true := by
    intro z hz
    have h := wm z (List.mem_append_left _ hz)
    exact ⟨(List.mem_append.mp h.1).resolve_left (off z hz),h.2⟩
  have tm : T ∈ left ++ [T] := base.last
  have stop : a = T := by
    rcases List.mem_append.mp am with ha | ha
    · obtain ⟨l,r,eq⟩ := split_point a left ha
      have pre : Trip R Y a (l ++ [a]) := by
        apply prefix_trip (r := r ++ [T]) (y := T)
        simpa [eq,List.append_assoc] using base
      have final := reverse_trip sym (redirect w (reverse_trip sym pre))
      have subset : ∀ z ∈ (l ++ [a]), z ∈ left := by
        intro z hz
        rw [eq]
        rcases List.mem_append.mp hz with hm | hm
        · exact List.mem_append_left _ hm
        · exact List.mem_append_right _ (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hm)))
      have inside : ∀ z ∈ (u ++ (l ++ [a]).reverse).reverse,
          z ∈ left ++ [T] ++ tail ∧ isRow z = true := by
        intro z hz
        rcases List.mem_append.mp (List.mem_reverse.mp hz) with hm | hm
        · exact ⟨List.mem_append_right _ (suffix _ hm).1,(suffix _ hm).2⟩
        · have zp := List.mem_append_left [T] (subset z (List.mem_reverse.mp hm))
          exact ⟨List.mem_append_left _ zp,sr _ zp⟩
      rcases List.mem_append.mp (List.mem_reverse.mp (sep _ final inside)) with h | h
      · exact (off T h tm).elim
      · exact ((List.pairwise_append.mp nd).2.2 T (subset T (List.mem_reverse.mp h))
          T List.mem_cons_self rfl).elim
    · exact List.mem_singleton.mp ha
  subst a
  refine ⟨_,prefix_trip w,?_⟩
  intro z hz
  rcases List.mem_append.mp hz with h | h
  · exact ⟨List.mem_cons_of_mem _ (suffix _ h).1,(suffix _ h).2⟩
  · have e := List.mem_singleton.mp h
    subst z; exact ⟨List.mem_cons_self,sr _ tm⟩

theorem lift_last (isRow : A → Bool) (p : List A) (b : Bool) :
    (segmentLift isRow b p).getLast?.map Prod.snd = p.getLast? := by
  induction p generalizing b with
  | nil => rfl
  | cons x p ih =>
    cases p with
    | nil => cases h : isRow x <;> simp [segmentLift,h]
    | cons y p =>
      have h : ∀ t, ∃ z, (segmentLift isRow t (y::p)).getLast? = some z := by
        intro t
        apply Option.ne_none_iff_exists'.mp
        intro e
        have ep := List.getLast?_eq_none_iff.mp e
        have hh := segmentLift_head isRow t y p
        rw [ep] at hh; cases hh
      obtain ⟨i,ei⟩ := h b
      obtain ⟨j,ej⟩ := h (!b)
      cases hx : isRow x
      · rw [segmentLift,if_neg (by rw [hx];decide)]
        change ([(_,x)] ++ segmentLift isRow b (y::p)).getLast?.map Prod.snd = _
        rw [List.getLast?_append,ei,List.getLast?_cons_cons]
        simpa [ei] using ih b
      · rw [segmentLift,if_pos hx]
        change ([(b,x),(!b,x)] ++ segmentLift isRow (!b) (y::p)).getLast?.map Prod.snd = _
        rw [List.getLast?_append,ej,List.getLast?_cons_cons]
        simpa [ej] using ih (!b)

theorem append_lift [DecidableEq A]
    (R : A → A → Prop) (isRow : A → Bool) (pre suf : List A)
    (Z F M X : A) (b c e : Bool)
    (ph : pre.head? = some Z) (zr : isRow Z = true)
    (pt : pre.getLast? = some F) (sf : isRow F = false)
    (sh : suf.head? = some M)
    (adj : Adjacent R (pre ++ suf)) (nd : (pre ++ suf).Nodup)
    (splice : Spliced R isRow suf (e,M) (c,X)) :
    Spliced R isRow (pre ++ suf) (b,Z) (c,X) := by
  obtain ⟨r,tr,nr,mr⟩ := splice
  let l := segmentLift isRow b pre
  have hl : l.head? = some (b,Z) := by
    obtain ⟨tail,h⟩ := List.head?_eq_some_iff.mp ph
    simp [l,h,segmentLift_head,zr]
  have al := adjacent_append_parts _ _ adj
  have nl := List.pairwise_append.mp nd
  refine ⟨l ++ r,⟨by simp [List.head?_append,hl],by simp [List.getLast?_append,tr.finish],?_⟩,
    ?_,?_⟩
  · refine adjacent_append _ _ (adjacent_segmentLift isRow R b _ al.1) tr.adj ?_
    intro u v hu hv
    have eM : (e,M) = v := Option.some.inj (tr.start.symm.trans hv)
    subst v
    have ue : u.2 = F := Option.some.inj
      (show some u.2 = some F by rw [← pt,← lift_last isRow pre b,hu];rfl)
    refine Or.inr ⟨al.2.2 _ _ (by rw [ue];exact pt) sh,?_⟩
    intro h;rw [ue,sf] at h;contradiction
  · rw [List.Nodup,List.pairwise_append]
    refine ⟨nodup_segmentLift _ _ _ nl.1,nr,?_⟩
    intro a ha c hc he;subst c
    exact nl.2.2 _ ((mem_segmentLift _ _ _ _).mp ha).1 _ ((mr a).mp hc).1 rfl
  · intro a
    unfold l
    simp only [List.mem_append,mem_segmentLift,mr,or_and_right]

/-- When the last row is allowed to start, *every* seam in the first
    segment admits every pair of endpoint tracks. -/
theorem last_start_splice [DecidableEq A]
    (R : A → A → Prop) (sym : ∀ x y, R x y → R y x) (isRow : A → Bool)
    (S tail : List A) (Y X first Z : A)
    (sh : S.head? = some Y) (sx : X ∈ S)
    (sr : ∀ y ∈ S, isRow y = true)
    (th : tail.head? = some first) (sf : isRow first = false)
    (tz : tail.getLast? = some Z) (zr : isRow Z = true)
    (adj : Adjacent R (S ++ tail)) (nd : (S ++ tail).Nodup) (b c : Bool) :
    Spliced R isRow (S ++ tail) (b,Z) (c,X) := by
  have sa := (adjacent_append_parts _ _ adj).1
  have sn := (List.pairwise_append.mp nd).1
  have hy : Y ∈ S := List.mem_reverse.mp (List.mem_of_getLast? (by simpa using sh))
  obtain ⟨route,ri,rh,rt⟩ := interval_between S Y X hy sx
  obtain ⟨M,mh⟩ : ∃ M, S.reverse.head? = some M := by
    apply Option.ne_none_iff_exists'.mp
    intro h
    have e := List.reverse_eq_nil_iff.mp (List.head?_eq_none_iff.mp h)
    rw [e] at sh;cases sh
  obtain ⟨l,e,lh,lt,la,ln,lm,_⟩ := row_walk_splice R sym isRow S.reverse route M Y X mh
    (by rw [List.getLast?_reverse,sh]) (adjacent_reverse sym _ sa)
    (List.pairwise_reverse.mpr (sn.imp fun h => Ne.symm h)) rh rt (interval_adjacent sym ri sa)
    (fun y hm => ⟨List.mem_reverse.mpr (interval_mem ri hm),sr _ (interval_mem ri hm)⟩) (!c)
  rw [Bool.not_not] at lt
  have a := adjacent_reverse sym _ adj
  have n : (S ++ tail).reverse.Nodup := List.pairwise_reverse.mpr (nd.imp fun h => Ne.symm h)
  rw [List.reverse_append] at a n
  have out := append_lift R isRow tail.reverse S.reverse Z first M X b c e
    (by rw [List.head?_reverse,tz]) zr (by rw [List.getLast?_reverse,th]) sf mh a n
    ⟨l,⟨lh,lt,la⟩,ln,lm⟩
  obtain ⟨p,hp,np,mp⟩ := out
  refine ⟨p,hp,np,?_⟩
  intro z
  simp only [mp,List.mem_append,List.mem_reverse,or_comm]

#print axioms reached_separator
#print axioms last_start_splice
end Knuth.Twins

