import FillGap
set_option autoImplicit false
namespace Knuth.Twins
open Frontier
universe u
variable {A : Type u}

theorem split_open (r : A → Bool) (Q : List A) :
    ∃ B W, Q = B ++ W ∧ (∀ y ∈ B, r y = true) ∧
      (W = [] ∨ ∃ w, W.head? = some w ∧ r w = false) := by
  induction Q with
  | nil => exact ⟨[],[],rfl,by simp,Or.inl rfl⟩
  | cons x Q ih =>
    cases h : r x with
    | false => exact ⟨[],x::Q,rfl,by simp,Or.inr ⟨x,rfl,h⟩⟩
    | true =>
      obtain ⟨B,W,e,m,f⟩ := ih
      exact ⟨x::B,W,by rw [e];rfl,fun y hy =>
        (List.mem_cons.mp hy).elim (fun eq => eq.symm ▸ h) (m _),f⟩

/-- Locate a marked run after a genuine singleton. -/
theorem isolate_run (r : A → Bool) (S tail : List A) (F X : A)
    (h : tail.head? = some F) (sf : r F = false) (m : X ∈ tail) (rx : r X = true) :
    ∃ L D W J, S ++ tail = L ++ D ++ W ∧
      (S ≠ [] → L.head? = S.head?) ∧ L.getLast? = some J ∧ r J = false ∧
      X ∈ D ∧ (∀ y ∈ D, r y = true) ∧ (W = [] ∨ ∃ K, W.head? = some K ∧ r K = false) := by
  obtain ⟨pre,post,e⟩ := split_point X tail m
  subst tail
  obtain ⟨u,l,eu,ru,ul⟩ := split_open r pre.reverse
  obtain ⟨v,w,ev,rv,vw⟩ := split_open r post
  have p : pre = l.reverse ++ u.reverse := by
    simpa using congrArg List.reverse eu
  have all : ∀ y ∈ u.reverse ++ X::v, r y = true := by
    intro y hy
    rcases List.mem_append.mp hy with a | a
    · exact ru _ (List.mem_reverse.mp a)
    · exact (List.mem_cons.mp a).elim (fun eq => eq.symm ▸ rx) (rv _)
  rcases ul with nil | ⟨J,jh,sj⟩
  · subst l
    simp only [List.reverse_nil,List.nil_append] at p
    rw [p,List.head?_append] at h
    have hf : (u.reverse ++ X::v).head? = some F := by rw [List.head?_append];exact h
    have fr := all F (List.mem_reverse.mp (List.mem_of_getLast? (by rw [List.getLast?_reverse,hf])))
    exact (Bool.false_ne_true (sf.symm.trans fr)).elim
  · exact ⟨S ++ l.reverse,u.reverse ++ X::v,w,J,by simp [p,ev,List.append_assoc],
      (by intro ne;cases S with | nil => contradiction | cons _ _ => rfl),
      by rw [List.getLast?_append,List.getLast?_reverse,jh];rfl,sj,
      List.mem_append_right _ List.mem_cons_self,all,vw⟩

theorem last_nonempty {x y : A} {p q : List A} (tl : (p ++ q).getLast? = some x)
    (hd : q.head? = some y) : q.getLast? = some x := by
  rw [List.getLast?_append] at tl
  cases h : q.getLast? with
  | none =>
    have emp := List.getLast?_eq_none_iff.mp h
    rw [emp] at hd;cases hd
  | some z => simpa [h] using tl

/-- The noninitial endpoint case of the splicing lemma. The returned
    orientations are opposite, so swapping both copies on every row
    suffices to set the initial orientation. -/
theorem noninitial_splice [DecidableEq A]
    (R : A → A → Prop) (sym : ∀ x y, R x y → R y x) (r : A → Bool)
    (S tail : List A) (Y X first Z : A)
    (hd : (S ++ tail).head? = some Y) (yr : r Y = true)
    (th : tail.head? = some first) (sf : r first = false)
    (tz : (S ++ tail).getLast? = some Z)
    (adj : Adjacent R (S ++ tail)) (nd : (S ++ tail).Nodup)
    (xm : X ∈ tail) (walk : List A) (w : Trip R Z X walk)
    (wm : ∀ a ∈ walk, a ∈ S ++ tail ∧ r a = true) :
    ∃ b, Spliced R r (S ++ tail) (b,Y) (!b,X) := by
  have xr := (wm X w.last).2
  have sh : S.head? = some Y := by
    cases S with
    | nil =>
      have e := Option.some.inj (th.symm.trans hd)
      subst first;exact (Bool.false_ne_true (sf.symm.trans yr)).elim
    | cons a _ => exact hd
  have ne : S ≠ [] := fun e => by rw [e] at sh;cases sh
  obtain ⟨L,D,W,J,eq,h,lt,sj,x,dr,rest⟩ := isolate_run r S tail first X th sf xm xr
  have lh := (h ne).trans sh
  rw [eq] at tz adj nd wm ⊢
  rcases rest with nil | ⟨K,wh,sk⟩
  · subst W
    rw [List.append_nil] at tz adj nd ⊢
    have dne : D ≠ [] := fun e => List.not_mem_nil (e ▸ x : X ∈ ([] : List A))
    obtain ⟨F,fh⟩ := Option.ne_none_iff_exists'.mp
      (show D.head? ≠ none from fun e => dne (List.head?_eq_none_iff.mp e))
    obtain ⟨a,i,ap,an,am⟩ := lane_end R sym r D F X fh dr
      (adjacent_append_parts _ _ adj).2.1 (List.pairwise_append.mp nd).2.1 x false
    exact ⟨true,append_lift R r L D Y J F X true false i lh yr lt sj fh adj nd
      ⟨a,ap,an,fun q => (am q).trans ⟨fun m => ⟨m,fun _ => dr _ m⟩,And.left⟩⟩⟩
  · exact pass_middle R sym r L D W Y J K Z X lh lt sj wh (last_nonempty tz wh)
      sk dr x adj nd walk w wm
#print axioms noninitial_splice
end Knuth.Twins

