import ParitySeam
set_option autoImplicit false
namespace Knuth
universe u
variable {A : Type u}

/-- When the separator is the final row of the first segment and the
last-segment return route attaches directly at that row, reserve on the outer
segments and insert the resulting excursion at the preserved separator rung. -/
theorem parity_splice_terminal_separator [DecidableEq A]
    (R : A → A → Prop) (sym : ∀ x y, R x y → R y x) (isRow : A → Bool)
    (rows path : List A) (Y X T : A)
    (rowhd : rows.head? = some Y) (rowAdj : Adjacent R rows) (rowNo : rows.Nodup)
    (allRow : ∀ x ∈ rows, isRow x = true)
    (pHd : path.head? = some Y) (pLast : path.getLast? = some X)
    (pAdj : Adjacent R path) (pNo : path.Nodup) (pMem : ∀ x ∈ path, x ∈ rows)
    (parity : ∃ k, path.length = k+k+1) (lastT : rows.getLast? = some T)
    (chunks : List (ReserveChunk A)) (route : List A) (first finish endpoint : A)
    (goods : ∀ b ∈ chunks, b.Good isRow R true)
    (alt : Adjacent Ne (chunks.map ReserveChunk.rows))
    (orig : Adjacent R (chunks.flatMap ReserveChunk.input))
    (hu : (chunks.flatMap ReserveChunk.input).Nodup)
    (subset : ∀ b ∈ chunks, ∀ y ∈ b.saved, y ∈ b.input)
    (savedRows : ∀ x ∈ route, isRow x = true)
    (savedExact : ∀ x, x ∈ route ↔ x ∈ chunks.flatMap ReserveChunk.saved)
    (returnU : route.Nodup) (returnAdj : Adjacent R route)
    (origEnd : (chunks.flatMap ReserveChunk.input).getLast? = some finish)
    (returnStart : route.head? = some finish) (returnEnd : route.getLast? = some endpoint)
    (startChosen : (chunks.flatMap ReserveChunk.output).head? = some (false,first))
    (entry : R T first) (entrySingle : isRow first = false) (exit : R endpoint T)
    (apart : ∀ z ∈ chunks.flatMap ReserveChunk.input, z ∉ rows) :
    ∃ p : List (Bool × A), p.head? = some (true,Y) ∧ p.getLast? = some (false,X) ∧
      Adjacent (SegmentMove isRow R) p ∧ p.Nodup ∧
      ∀ a, a ∈ p ↔ a.2 ∈ rows ∨
        (a.2 ∈ chunks.flatMap ReserveChunk.input ∧ (a.1 = true → isRow a.2 = true)) := by
  obtain ⟨d,dn,da,dh,dl,dm⟩ := reservation_splice chunks isRow R true route finish endpoint
    (false,first) goods alt orig hu subset savedRows savedExact returnU returnAdj origEnd returnStart returnEnd startChosen
  have enter : SegmentMove isRow R (true,T) (false,first) :=
    Or.inr ⟨entry,fun _ e => by rw [entrySingle] at e; contradiction⟩
  have leave : SegmentMove isRow R (false,endpoint) (false,T) :=
    Or.inr ⟨exit,fun _ _ => rfl⟩
  have da' : Adjacent (SegmentMove isRow R) (d ++ [(false,T)]) := by
    refine adjacent_append _ _ da (by trivial) ?_
    intro u v uLast vFirst
    have eu := Option.some.inj (dl.symm.trans uLast)
    have ev : (false,T) = v := Option.some.inj vFirst
    subst u
    subst v
    exact leave
  have all : Adjacent (SegmentMove isRow R) ((true,T) :: (d ++ [(false,T)])) := by
    change Adjacent (SegmentMove isRow R) ([(true,T)] ++ (d ++ [(false,T)]))
    refine adjacent_append _ _ (by trivial) da' ?_
    intro u v uLast vFirst
    have eu : (true,T) = u := Option.some.inj uLast
    have eq : (d ++ [(false,T)]).head? = some (false,first) := by simp [List.head?_append,dh]
    have ev := Option.some.inj (eq.symm.trans vFirst)
    subst u
    subst v
    exact enter
  obtain ⟨p,p₁,p₂,p₃,p₄,pm⟩ := parity_splice_with_separator_detour R sym isRow rows path Y X T
    rowhd rowAdj rowNo allRow pHd pLast pAdj pNo pMem parity lastT d dn
      (fun z hz => apart z.2 ((dm z).mp hz).1) all
  exact ⟨p,p₁,p₂,p₃,p₄,fun a => by rw [pm,dm]⟩

#print axioms parity_splice_terminal_separator
end Knuth
