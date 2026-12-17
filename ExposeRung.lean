import InnerNeighbor
set_option autoImplicit false
namespace Knuth.Twins
open Frontier
universe u
variable {A : Type u}

/-- A version retaining the forward path as an actual prefix, so we can
    rotate about an unreserved rung without presuming the existence of one. -/
theorem reservation_front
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
    let l := chunks.flatMap ReserveChunk.output ++ route.map (fun x => (!chosen,x))
    l.Nodup ∧ Adjacent (SegmentMove isRow R) l ∧
      l.head? = some start ∧ l.getLast? = some (!chosen,endpoint) ∧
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
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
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



theorem force_rung (N : A) (l : List A) (hn : N ∈ l) (t : Bool) :
    ∃ b p q, rungZig b l = p ++ [(t,N),(!t,N)] ++ q := by
  induction l with
  | nil => cases hn
  | cons x l ih =>
    rcases List.mem_cons.mp hn with e | h
    · subst x
      exact ⟨t,[],rungZig (!t) l,rfl⟩
    · obtain ⟨b,p,q,eq⟩ := ih h
      exact ⟨!b,[(!b,x),(b,x)] ++ p,q,by simp [rungZig,eq,List.append_assoc]⟩

theorem exposed_runs [DecidableEq A]
    (R : A → A → Prop) (r : A → Bool) (route : List A) (t b : Bool)
    (runs : List (Bool × List A)) (l : List A) (N : A) (hl : (true,l) ∈ runs)
    (n : N ∈ l) (off : ∀ y ∈ route, y ∉ l)
    (good : ∀ c ∈ runs, c.2 ≠ [] ∧ ∀ y ∈ c.2, r y = c.1)
    (adj : Adjacent R (runs.flatMap Prod.snd)) (nd : (runs.flatMap Prod.snd).Nodup)
    (rm : ∀ x ∈ route, r x = true)
    (ranges : ∀ l, (true,l) ∈ runs → ∃ p m t, l = p ++ m ++ t ∧
        ∀ y ∈ l, y ∈ route ↔ y ∈ m) :
    ∃ cs : List (ReserveChunk A), cs.flatMap ReserveChunk.input = runs.flatMap Prod.snd ∧
      cs.map ReserveChunk.rows = runs.map Prod.fst ∧
      (∀ k ∈ cs, k.Good r R t) ∧
      (∀ k ∈ cs, ∀ y, y ∈ k.saved ↔ y ∈ k.input ∧ y ∈ route) ∧
      ∃ p q, cs.flatMap ReserveChunk.output = p ++ [(b,N),(!b,N)] ++ q := by
  obtain ⟨pre,post,e⟩ := split_point _ _ hl
  obtain ⟨g,h⟩ := good _ hl
  have lk := block_properties runs Prod.snd R nd adj _ hl
  obtain ⟨start,p,q,eq⟩ := force_rung N l n b
  have free := freeRowChunk_good l r R t start g lk.1 lk.2 h
  let k := freeRowChunk start l
  subst runs
  rw [List.flatMap_append,List.flatMap_cons] at adj nd
  have ha := adjacent_append_parts _ _ adj
  have hn := List.pairwise_append.mp nd
  obtain ⟨a,ae,ac,ag,am⟩ := reserve_runs R r pre route t
    (fun z hz => good z (List.mem_append_left _ hz)) ha.1 hn.1 rm
    (fun z hz => ranges z (List.mem_append_left _ hz))
  obtain ⟨d,de,dc,dg,dm⟩ := reserve_runs R r post route t
    (fun z hz => good z (List.mem_append_right _ (List.mem_cons_of_mem _ hz)))
    (adjacent_append_parts _ _ ha.2.1).2.1 (List.pairwise_append.mp hn.2.1).2.1 rm
    (fun z hz => ranges z (List.mem_append_right _ (List.mem_cons_of_mem _ hz)))
  refine ⟨a ++ k::d,?_,?_,?_,?_,a.flatMap ReserveChunk.output ++ p,
    q ++ d.flatMap ReserveChunk.output,?_⟩
  · simp [k,freeRowChunk,ae,de]
  · simp [k,freeRowChunk,ac,dc]
  · intro c hc
    rcases List.mem_append.mp hc with ha | hz
    · exact ag _ ha
    · rcases List.mem_cons.mp hz with eq | hd
      · subst c;exact free
      · exact dg _ hd
  · intro c hc
    rcases List.mem_append.mp hc with ha | hz
    · exact am _ ha
    · rcases List.mem_cons.mp hz with ec | hd
      · subst c;intro y
        exact ⟨by simp [k,freeRowChunk],fun e => (off y e.2 e.1).elim⟩
      · exact dm _ hd
  · simp [k,freeRowChunk,eq,List.append_assoc]

theorem expose_walk [DecidableEq A]
    (R : A → A → Prop) (sym : ∀ x y, R x y → R y x) (r : A → Bool)
    (runs : List (Bool × List A)) (walk : List A) (Y q X : A)
    (hd : (runs.flatMap Prod.snd).head? = some Y) (tl : (runs.flatMap Prod.snd).getLast? = some q)
    (adj : Adjacent R (runs.flatMap Prod.snd)) (nd : (runs.flatMap Prod.snd).Nodup)
    (alt : Adjacent Ne (runs.map Prod.fst))
    (good : ∀ k ∈ runs, k.2 ≠ [] ∧ ∀ y ∈ k.2, r y = k.1)
    (w : Trip R q X walk) (wm : ∀ x ∈ walk, x ∈ runs.flatMap Prod.snd ∧ r x = true)
    (l : List A) (N : A) (hl : (true,l) ∈ runs) (n : N ∈ l)
    (off : ∀ y ∈ walk, y ∉ l)
    (chosen oriented : Bool) :
    ∃ (b : Bool) (left right : List (Bool × A)),
      let p := left ++ [(oriented,N),(!oriented,N)] ++ right
      Trip (SegmentMove r R) (b,Y) (!chosen,X) p ∧ p.Nodup ∧
        (∀ a, a ∈ p ↔ a.2 ∈ runs.flatMap Prod.snd ∧ (a.1 = true → r a.2 = true)) := by
  obtain ⟨route,rh,re,ra,rn,rm,support,ranges⟩ := align_walk_to_runs_support R sym r runs walk q X
    good adj nd w.start w.finish w.adj wm
  obtain ⟨cs,ce,cr,cg,cm,left,right,lr⟩ := exposed_runs R r route chosen oriented runs l N hl n
    (support l hl off) good adj nd (fun x hx => (rm x hx).2) ranges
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
    have he := (forward_ends cs r R chosen cg).1
    rw [ce,hd] at he
    cases e : (cs.flatMap ReserveChunk.output).head? with
    | none => rw [e] at he; cases he
    | some p =>
      rw [e] at he
      exact ⟨p.1,congrArg some (Prod.ext rfl (Option.some.inj he))⟩
  obtain ⟨b,fb⟩ := start
  have inputNo : (cs.flatMap ReserveChunk.input).Nodup := ce.symm ▸ nd
  have full := reservation_front cs r R chosen route q X
    (b,Y) cg (cr.symm ▸ alt) (ce.symm ▸ adj) inputNo subset
    (fun x hx => (rm x hx).2) exactRows rn ra (ce.symm ▸ tl) rh re fb
  dsimp only at full
  rw [lr,List.append_assoc (left ++ [_,_]) right,ce] at full
  obtain ⟨pn,pa,ph,pe,pm⟩ := full
  exact ⟨b,left,right ++ route.map (fun x => (!chosen,x)),⟨ph,pe,pa⟩,pn,pm⟩

theorem rotate_prefix {R : A → A → Prop} (sym : ∀ x y, R x y → R y x)
    (l d : List A) (x y e f : A)
    (old : Trip R x y (l ++ [e,f] ++ d)) (no : (l ++ [e,f] ++ d).Nodup) (h : R x f) :
    ∃ p, Trip R e y p ∧ p.Nodup ∧ p.Perm (l ++ [e,f] ++ d) := by
  have split : l ++ [e,f] ++ d = (l ++ [e]) ++ f::d := by simp [List.append_assoc]
  rw [split] at old no ⊢
  have a := adjacent_append_parts (l ++ [e]) (f::d) old.adj
  have hd : (l ++ [e]).head? = some x := by simpa [List.head?_append] using old.start
  have perm := (List.reverse_perm (l ++ [e])).append_right (f::d)
  refine ⟨_,⟨?_,?_,?_⟩,perm.nodup_iff.mpr no,perm⟩
  · rw [List.head?_append,List.head?_reverse,List.getLast?_concat]; rfl
  · have t := (suffix_trip old).finish
    rw [List.getLast?_append,t];rfl
  · refine adjacent_append _ _ (adjacent_reverse sym _ a.1) a.2.1 ?_
    intro i j hi hj
    rw [List.getLast?_reverse,hd] at hi
    have ei := Option.some.inj hi
    have ej : f = j := Option.some.inj hj
    subst i;subst j;exact h

#print axioms expose_walk
#print axioms rotate_prefix
end Knuth.Twins

