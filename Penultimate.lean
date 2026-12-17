import RowWalkSplice
set_option autoImplicit false
namespace Knuth
universe u
variable {A : Type u}

/- Refine the earlier reservation proof with the exact final rung used
   to pass to the reserved return track. -/
theorem reservation_splice_rung
    (chunks : List (ReserveChunk A)) (isRow : A → Bool) (R : A → A → Prop)
    (chosen : Bool) (route : List A) (finish endpoint : A) (start : Bool × A)
    (goods : ∀ b ∈ chunks, b.Good isRow R chosen)
    (alt : Adjacent Ne (chunks.map ReserveChunk.rows))
    (orig : Adjacent R (chunks.flatMap ReserveChunk.input))
    (hu : (chunks.flatMap ReserveChunk.input).Nodup)
    (subset : ∀ b ∈ chunks, ∀ y ∈ b.saved, y ∈ b.input)
    (savedRows : ∀ x ∈ route, isRow x = true)
    (savedExact : ∀ x, x ∈ route ↔ x ∈ chunks.flatMap ReserveChunk.saved)
    (returnU : route.Nodup) (returnAdj : Adjacent R route)
    (origEnd : (chunks.flatMap ReserveChunk.input).getLast? = some finish)
    (returnStart : route.head? = some finish) (returnEnd : route.getLast? = some endpoint)
    (startChosen : (chunks.flatMap ReserveChunk.output).head? = some start) :
    ∃ l : List (Bool × A), l.Nodup ∧ Adjacent (SegmentMove isRow R) l ∧
      l.head? = some start ∧ l.getLast? = some (!chosen,endpoint) ∧
      (∃ u v, l = u ++ [(chosen,finish), (!chosen,finish)] ++ v) ∧
      ∀ p, p ∈ l ↔ p.2 ∈ chunks.flatMap ReserveChunk.input ∧
        (p.1 = true → isRow p.2 = true) := by
  let front := chunks.flatMap ReserveChunk.output
  let back := route.map (fun x => (!chosen,x))
  have forwardAdj := assemble_forward chunks isRow R chosen goods alt orig
  have returnEdges : Adjacent (SegmentMove isRow R) back :=
    adjacent_map (S := SegmentMove isRow R) (fun x => (!chosen,x))
      (fun _ _ h => Or.inr ⟨h, fun _ _ => rfl⟩) route returnAdj
  have hf : finish ∈ route := List.mem_reverse.mp (List.mem_of_getLast? (by simpa using returnStart))
  have hEnd : front.getLast? = some (chosen,finish) := by
    have f := (forward_ends chunks isRow R chosen goods).2
    rw [origEnd] at f
    change front.getLast?.map Prod.snd = some finish at f
    cases eq : front.getLast? with
    | none => rw [eq] at f; cases f
    | some p =>
        rw [eq] at f
        have h : p.2 = finish := Option.some.inj f
        have hm : p ∈ front := List.mem_of_getLast? eq
        have hp := (forward_mem chunks isRow R chosen goods hu subset p).mp hm
        have row : isRow p.2 = true := h.symm ▸ savedRows finish hf
        have hs : p.2 ∈ chunks.flatMap ReserveChunk.saved := h.symm ▸ (savedExact finish).mp hf
        have hc := hp.2
        rw [if_pos row] at hc
        exact congrArg some (Prod.ext (hc hs) h)
  have hdFront : front.Nodup := forward_nodup chunks isRow R chosen goods hu
  have hdBack : back.Nodup := by
    change List.Pairwise (fun a b => a ≠ b) (route.map (fun x => (!chosen,x)))
    rw [List.pairwise_map]
    exact returnU.imp fun h eq => h (congrArg Prod.snd eq)
  refine ⟨front ++ back, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.Nodup, List.pairwise_append]
    refine ⟨hdFront,hdBack,?_⟩
    intro p hp q hq eq
    subst q
    obtain ⟨hb,hm⟩ := (mem_straight _ _ _).mp hq
    have fc := ((forward_mem chunks isRow R chosen goods hu subset p).mp hp).2
    rw [if_pos (savedRows p.2 hm)] at fc
    have he := fc ((savedExact p.2).mp hm)
    have contra : chosen = !chosen := he.symm.trans hb
    cases chosen <;> contradiction
  · apply adjacent_append _ _ forwardAdj returnEdges
    intro p q hp hq
    rw [hEnd] at hp
    have eqP : (chosen,finish) = p := Option.some.inj hp
    change (route.map (fun x => (!chosen,x))).head? = some q at hq
    rw [List.head?_map, returnStart] at hq
    have eqQ : (!chosen,finish) = q := Option.some.inj hq
    subst p
    subst q
    exact Or.inl ⟨rfl,savedRows finish hf,by change chosen ≠ !chosen; cases chosen <;> decide⟩
  · simp [List.head?_append, front, startChosen]
  · simp [List.getLast?_append, back, returnEnd]
  · obtain ⟨u,hu⟩ := List.getLast?_eq_some_iff.mp hEnd
    have bh : back.head? = some (!chosen,finish) := by
      simp [back,returnStart]
    obtain ⟨v,hv⟩ := List.head?_eq_some_iff.mp bh
    exact ⟨u,v,by rw [hu,hv];simp [List.append_assoc]⟩
  · intro p
    rw [List.mem_append]
    change (p ∈ chunks.flatMap ReserveChunk.output ∨ p ∈ route.map (fun x => (!chosen,x))) ↔ _
    rw [forward_mem chunks isRow R chosen goods hu subset p, mem_straight]
    constructor
    · intro h
      rcases h with ⟨hm, hp⟩ | ⟨_,hr⟩
      · refine ⟨hm,?_⟩
        intro htrue
        cases eq : isRow p.2
        · simp [eq,htrue] at hp
        · rfl
      · obtain ⟨b,hb,hmem⟩ := List.mem_flatMap.mp ((savedExact p.2).mp hr)
        exact ⟨List.mem_flatMap.mpr ⟨b,hb,subset b hb _ hmem⟩, fun _ => savedRows _ hr⟩
    · intro h
      by_cases hr : p.2 ∈ route
      · by_cases track : p.1 = chosen
        · exact Or.inl ⟨h.1, by rw [if_pos (savedRows p.2 hr)]; exact fun _ => track⟩
        · exact Or.inr ⟨Bool.eq_not_of_ne track, hr⟩
      · apply Or.inl
        refine ⟨h.1,?_⟩
        by_cases hr' : isRow p.2 = true
        · rw [if_pos hr']
          exact fun hh => (hr ((savedExact p.2).mpr hh)).elim
        · rw [if_neg hr']
          cases eq : p.1
          · rfl
          · exact (hr' (h.2 eq)).elim

theorem row_walk_splice_rung [DecidableEq A]
    (R : A → A → Prop) (sym : ∀ x y, R x y → R y x) (isRow : A → Bool)
    (Q walk : List A) (Y q X : A)
    (hd : Q.head? = some Y) (tl : Q.getLast? = some q)
    (adj : Adjacent R Q) (nd : Q.Nodup)
    (wh : walk.head? = some q) (we : walk.getLast? = some X)
    (wa : Adjacent R walk) (wm : ∀ x ∈ walk, x ∈ Q ∧ isRow x = true)
    (chosen : Bool) :
    ∃ (front : List (Bool × A)) (b : Bool), front.head? = some (b,Y) ∧
      front.getLast? = some (!chosen,X) ∧ Adjacent (SegmentMove isRow R) front ∧
      front.Nodup ∧ (∀ a, a ∈ front ↔ a.2 ∈ Q ∧ (a.1 = true → isRow a.2 = true)) ∧
      (∃ u v, front = u ++ [(chosen,q), (!chosen,q)] ++ v) := by
  obtain ⟨runs,rq,alt,good⟩ := split_runs isRow Q
  subst Q
  obtain ⟨route,rh,re,ra,rn,rm,_,ranges⟩ := align_walk_to_runs_support R sym isRow runs walk q X
    good adj nd wh we wa wm
  obtain ⟨cs,ce,cr,cg,cm⟩ := reserve_runs R isRow runs route chosen good adj nd
    (fun x hx => (rm x hx).2) ranges
  have exactRows : ∀ x, x ∈ route ↔ x ∈ cs.flatMap ReserveChunk.saved := by
    intro x
    constructor
    · intro hx
      have hm := (rm x hx).1
      rw [← ce] at hm
      obtain ⟨c,hc,mc⟩ := List.mem_flatMap.mp hm
      exact List.mem_flatMap.mpr ⟨c,hc,(cm c hc x).mpr ⟨mc,hx⟩⟩
    · intro hx
      obtain ⟨c,hc,mc⟩ := List.mem_flatMap.mp hx
      exact ((cm c hc x).mp mc).2
  have subset : ∀ b ∈ cs, ∀ y ∈ b.saved, y ∈ b.input :=
    fun b hb y hy => ((cm b hb y).mp hy).1
  have start : ∃ b, (cs.flatMap ReserveChunk.output).head? = some (b,Y) := by
    have he := (forward_ends cs isRow R chosen cg).1
    rw [ce,hd] at he
    cases e : (cs.flatMap ReserveChunk.output).head? with
    | none => rw [e] at he; cases he
    | some p =>
      rw [e] at he
      exact ⟨p.1,congrArg some (Prod.ext rfl (Option.some.inj he))⟩
  obtain ⟨b,fb⟩ := start
  have inputNo : (cs.flatMap ReserveChunk.input).Nodup := ce.symm ▸ nd
  obtain ⟨p,pn,pa,ph,pe,rung,pm⟩ := reservation_splice_rung cs isRow R chosen route q X
    (b,Y) cg (cr.symm ▸ alt) (ce.symm ▸ adj) inputNo subset
    (fun x hx => (rm x hx).2) exactRows rn ra (ce.symm ▸ tl) rh re fb
  refine ⟨p,b,ph,pe,pa,pn,by rw [← ce]; exact pm,rung⟩

/-- Remove a final single-copy vertex, run the reservation construction at
    its predecessor, then reinsert the singleton on the final rung. -/
theorem single_last_splice [DecidableEq A]
    (R : A → A → Prop) (sym : ∀ x y, R x y → R y x) (flag : A → Bool)
    (L route : List A) (Y Z q X : A)
    (hd : L.head? = some Y) (tl : L.getLast? = some Z)
    (adj : Adjacent R (L ++ [q])) (nd : (L ++ [q]).Nodup)
    (ys : flag Y = false) (qs : flag q = false)
    (wh : route.head? = some Z) (we : route.getLast? = some X)
    (wa : Adjacent R route) (wm : ∀ x ∈ route, x ∈ L ++ [q] ∧ flag x = true) :
    ∃ out : List (Bool × A), out.head? = some (false,Y) ∧
      out.getLast? = some (true,X) ∧ Adjacent (SegmentMove flag R) out ∧ out.Nodup ∧
      (∀ a, a ∈ out ↔ a.2 ∈ L ++ [q] ∧ (a.1 = true → flag a.2 = true)) := by
  have la := adjacent_append_parts L [q] adj
  have edge : R Z q := la.2.2 Z q tl rfl
  have nl := List.pairwise_append.mp nd
  have inL : ∀ x ∈ route, x ∈ L ∧ flag x = true := by
    intro x hx
    obtain ⟨m,f⟩ := wm x hx
    refine ⟨(List.mem_append.mp m).resolve_right ?_,f⟩
    intro h
    obtain rfl := List.mem_singleton.mp h
    rw [qs] at f
    contradiction
  obtain ⟨path,b,hp,tp,pa,pn,pm,u,v,eq⟩ := row_walk_splice_rung R sym flag L route Y Z X
    hd tl la.1 nl.1 wh we wa inL false
  have b0 : b = false := by
    cases b
    · rfl
    have em : (true,Y) ∈ path := List.mem_reverse.mp
      (List.mem_of_getLast? (by simpa only [List.getLast?_reverse] using hp))
    have con : flag Y = true := ((pm _).mp em).2 rfl
    rw [ys] at con
    contradiction
  subst b
  subst path
  have det : Adjacent (SegmentMove flag R) [(false,Z),(false,q),(true,Z)] :=
    ⟨Or.inr ⟨edge,fun _ h => False.elim (by change flag q = true at h; simp [qs] at h)⟩,
      Or.inr ⟨sym Z q edge,fun h _ => False.elim (by change flag q = true at h; simp [qs] at h)⟩,trivial⟩
  have sep : ∀ z ∈ [(false,q)], z ∉ u ++ [(false,Z),(true,Z)] ++ v := by
    intro z hz h
    obtain rfl := List.mem_singleton.mp hz
    exact nl.2.2 q ((pm _).mp h).1 q List.mem_cons_self rfl
  obtain ⟨oa,on,oh,ot,om⟩ := insert_edge_excursion u v (false,Z) (true,Z) [(false,q)] pa pn det
    (by simp) sep
  refine ⟨_,oh.trans hp,ot.trans tp,oa,on,?_⟩
  intro a
  simp only [Bool.not_false] at pm
  rw [om,pm,List.mem_append,List.mem_singleton,List.mem_singleton]
  rcases a with ⟨b,a⟩
  cases b
  · simp
  · simp only [Prod.mk.injEq, Bool.true_eq_false, false_and, or_false,forall_const]
    constructor
    · exact fun h => ⟨Or.inl h.1,h.2⟩
    · rintro ⟨ha,f⟩
      refine ⟨ha.resolve_right ?_,f⟩
      intro eq
      subst a
      rw [qs] at f
      contradiction

end Knuth
#print axioms Knuth.row_walk_splice_rung
#print axioms Knuth.single_last_splice

