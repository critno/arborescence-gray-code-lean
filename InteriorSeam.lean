import RowWalkSplice
set_option autoImplicit false
namespace Knuth
universe u
variable {A : Type u}

theorem remove_twin_ends {R : (Bool × A) → (Bool × A) → Prop} {T : A} {l : List A}
    {isRow : A → Bool} {p : List (Bool × A)}
    (ph : p.head? = some (true,T)) (pt : p.getLast? = some (false,T))
    (pn : p.Nodup) (pa : Adjacent R p) (nt : T ∉ l)
    (pm : ∀ a, a ∈ p ↔ a.2 ∈ T::l ∧ (a.1 = true → isRow a.2 = true)) :
    ∃ d : List (Bool × A), Adjacent R ((true,T) :: d ++ [(false,T)]) ∧ d.Nodup ∧
      (∀ a, a ∈ d ↔ a.2 ∈ l ∧ (a.1 = true → isRow a.2 = true)) := by
  obtain ⟨t,he⟩ := List.head?_eq_some_iff.mp ph
  subst p
  have te : t.getLast? = some (false,T) := by
    cases t with
    | nil => simp at pt
    | cons _ _ => exact pt
  obtain ⟨d,ed⟩ := List.getLast?_eq_some_iff.mp te
  subst t
  rw [List.nodup_cons,List.Nodup,List.pairwise_append] at pn
  refine ⟨d,pa,pn.2.1,?_⟩
  intro a
  have keep : a ∈ d → a ∈ (true,T) :: (d ++ [(false,T)]) :=
    fun h => List.mem_cons_of_mem _ (List.mem_append_left _ h)
  constructor
  · intro h
    obtain ⟨m,v⟩ := (pm a).mp (keep h)
    refine ⟨?_,v⟩
    rcases List.mem_cons.mp m with ht | hl
    · cases a with
      | mk b x =>
        change x = T at ht
        subst x
        cases b
        · exact (pn.2.2.2 _ h _ List.mem_cons_self rfl).elim
        · exact (pn.1 (List.mem_append_left _ h)).elim
    · exact hl
  · intro h
    have hm := (pm a).mpr ⟨List.mem_cons_of_mem _ h.1,h.2⟩
    rcases List.mem_cons.mp hm with e | m
    · subst a; exact (nt h.1).elim
    · rcases List.mem_append.mp m with hm | e
      · exact hm
      · have eq := List.mem_singleton.mp e
        subst a; exact (nt h.1).elim

/-- Interior or terminal separator with an arbitrary suffix walk, including
    arbitrary direction, repetitions, and re-entries into a later row run.
    No cut-vertex, quotient routing, or detour certificate is needed.
    The two row intervals overlap at T and the tail excludes T. -/
theorem parity_splice_interior_separator [DecidableEq A]
    (R : A → A → Prop) (sym : ∀ x y, R x y → R y x) (isRow : A → Bool)
    (rows tail path walk : List A) (Y X T q : A)
    (hd : rows.head? = some Y) (sep : rows.getLast? = some T)
    (adj : Adjacent R (rows ++ tail)) (nd : (rows ++ tail).Nodup)
    (allRow : ∀ x ∈ rows, isRow x = true)
    (pHd : path.head? = some Y) (pLast : path.getLast? = some X)
    (pAdj : Adjacent R path) (pNo : path.Nodup) (pMem : ∀ x ∈ path, x ∈ rows)
    (parity : ∃ k, path.length = k+k+1)
    (tl : (T::tail).getLast? = some q)
    (wh : walk.head? = some q) (we : walk.getLast? = some T)
    (wa : Adjacent R walk) (wm : ∀ x ∈ walk, x ∈ T::tail ∧ isRow x = true) :
    ∃ p : List (Bool × A), p.head? = some (true,Y) ∧ p.getLast? = some (false,X) ∧
      Adjacent (SegmentMove isRow R) p ∧ p.Nodup ∧
      ∀ a, a ∈ p ↔ a.2 ∈ rows ++ tail ∧ (a.1 = true → isRow a.2 = true) := by
  have sa : Adjacent R (T :: tail) ∧ (T :: tail).Nodup := by
    obtain ⟨pre,eq⟩ := List.getLast?_eq_some_iff.mp sep
    rw [eq,List.append_assoc] at adj nd
    exact ⟨(adjacent_append_parts pre _ adj).2.1,(List.pairwise_append.mp nd).2.1⟩
  obtain ⟨p,b,ph,pt,pa,pn,pm,pb⟩ := row_walk_splice R sym isRow
    (T::tail) walk T q T rfl tl sa.1 sa.2 wh we wa wm true
  have bt := pb rfl
  subst b
  obtain ⟨d,da,dn,dm⟩ := remove_twin_ends ph pt pn pa (List.nodup_cons.mp sa.2).1 pm
  have parts := List.pairwise_append.mp nd
  obtain ⟨l,lh,lt,la,ln,lm⟩ := parity_splice_with_separator_detour R sym isRow
    rows path Y X T hd (adjacent_append_parts _ _ adj).1 parts.1 allRow pHd pLast pAdj pNo
    pMem parity sep d dn (fun z hz hm => parts.2.2 z.2 hm z.2 ((dm z).mp hz).1 rfl) da
  refine ⟨l,lh,lt,la,ln,?_⟩
  intro a
  rw [lm,dm,List.mem_append]
  constructor
  · intro h
    rcases h with h | h
    · exact ⟨Or.inl h,fun _ => allRow _ h⟩
    · exact ⟨Or.inr h.1,h.2⟩
  · intro h
    exact h.1.elim Or.inl (fun m => Or.inr ⟨m,h.2⟩)
#print axioms parity_splice_interior_separator
end Knuth

