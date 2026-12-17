import ParitySeam
set_option autoImplicit false
namespace Knuth
universe u v
variable {A : Type u} {I : Type v}

/-- Removing cycles preserves the two endpoints of a nonempty walk.
    No symmetry or decidability is required of its edge relation. -/
theorem simple_subwalk (R : I → I → Prop) (l : List I) (x y : I)
    (hd : l.head? = some x) (tl : l.getLast? = some y) (a : Adjacent R l) :
    ∃ p : List I, p.head? = some x ∧ p.getLast? = some y ∧
      Adjacent R p ∧ p.Nodup ∧ ∀ z ∈ p, z ∈ l := by
  classical
  induction l generalizing x with
  | nil => cases hd
  | cons b l ih =>
    have bx : b = x := Option.some.inj hd
    subst x
    cases l with
    | nil =>
      exact ⟨[b],rfl,tl,by trivial,by simp,fun _ h => h⟩
    | cons c l =>
      obtain ⟨p,ph,pt,pa,pn,pm⟩ := ih c rfl tl a.2
      by_cases h : b ∈ p
      · obtain ⟨pre,post,e⟩ := split_point _ _ h
        subst p
        refine ⟨b :: post,rfl,?_,(adjacent_append_parts pre _ pa).2.1,
          (List.pairwise_append.mp pn).2.1,fun z hz =>
            List.mem_cons_of_mem b (pm z (List.mem_append_right pre hz))⟩
        rw [List.getLast?_append] at pt
        cases hq : (b::post).getLast? with
        | none => cases List.getLast?_eq_none_iff.mp hq
        | some t => simpa [hq] using pt
      · obtain ⟨post,he⟩ := List.head?_eq_some_iff.mp ph
        subst p
        exact ⟨b::c::post,rfl,pt,⟨a.1,pa⟩,List.nodup_cons.mpr ⟨h,pn⟩,
          fun z hz => (List.mem_cons.mp hz).elim
            (fun e => e ▸ List.mem_cons_self) (fun m => List.mem_cons_of_mem b (pm _ m))⟩

/-- Partition the base list into nonempty maximal monochromatic runs. -/
theorem split_runs (isRow : A → Bool) (Q : List A) :
    ∃ runs : List (Bool × List A), runs.flatMap Prod.snd = Q ∧
      Adjacent Ne (runs.map Prod.fst) ∧
      ∀ c ∈ runs, c.2 ≠ [] ∧ ∀ y ∈ c.2, isRow y = c.1 := by
  induction Q with
  | nil => exact ⟨[],rfl,by trivial,by simp⟩
  | cons y Q ih =>
    obtain ⟨runs,e,h,g⟩ := ih
    subst Q
    cases runs with
    | nil =>
      refine ⟨[(isRow y,[y])],rfl,by trivial,?_⟩
      simp
    | cons c runs =>
      by_cases t : isRow y = c.1
      · refine ⟨(c.1,y::c.2)::runs,rfl,h,?_⟩
        intro d hd
        rcases List.mem_cons.mp hd with eq | m
        · subst d
          refine ⟨by simp,?_⟩
          intro a ha
          rcases List.mem_cons.mp ha with e | hm
          · subst a; exact t
          · exact (g c List.mem_cons_self).2 a hm
        · exact g d (List.mem_cons_of_mem _ m)
      · refine ⟨(isRow y,[y])::c::runs,rfl,⟨t,h⟩,?_⟩
        intro d hd
        rcases List.mem_cons.mp hd with eq | m
        · subst d; simp
        · exact g d m

theorem identify_block {B : Type v} (items : List B) (f : B → List A)
    (hu : (items.flatMap f).Nodup) (x : A)
    (i : B) (hi : i ∈ items) (j : B) (hj : j ∈ items)
    (hix : x ∈ f i) (hjx : x ∈ f j) : i = j := by
  induction items with
  | nil => cases hi
  | cons c l ih =>
    rw [List.flatMap_cons,List.Nodup,List.pairwise_append] at hu
    rcases List.mem_cons.mp hi with e | m
    · subst i
      rcases List.mem_cons.mp hj with e | n
      · exact e.symm
      · exact (hu.2.2 x hix x (List.mem_flatMap.mpr ⟨j,n,hjx⟩) rfl).elim
    · rcases List.mem_cons.mp hj with e | n
      · subst j
        exact (hu.2.2 x hjx x (List.mem_flatMap.mpr ⟨i,m,hix⟩) rfl).elim
      · exact ih hu.2.1 m n

theorem block_properties {B : Type v} (items : List B) (f : B → List A)
    (R : A → A → Prop)
    (hn : (items.flatMap f).Nodup) (ha : Adjacent R (items.flatMap f))
    (i : B) (hi : i ∈ items) : (f i).Nodup ∧ Adjacent R (f i) := by
  obtain ⟨l,t,h⟩ := split_point i items hi
  subst items
  rw [List.flatMap_append,List.flatMap_cons] at hn ha
  exact ⟨(List.pairwise_append.mp (List.pairwise_append.mp hn).2.1).1,
    (adjacent_append_parts _ _ (adjacent_append_parts _ _ ha).2.1).1⟩

def RunId (runs : List (Bool × List A)) := {l : List A // (true,l) ∈ runs}

theorem align_walk_to_runs_support
    (R : A → A → Prop) (sym : ∀ x y, R x y → R y x) (isRow : A → Bool)
    (runs : List (Bool × List A)) (walk : List A) (q X : A)
    (good : ∀ c ∈ runs, c.2 ≠ [] ∧ ∀ y ∈ c.2, isRow y = c.1)
    (adj : Adjacent R (runs.flatMap Prod.snd)) (nd : (runs.flatMap Prod.snd).Nodup)
    (wh : walk.head? = some q) (we : walk.getLast? = some X)
    (wa : Adjacent R walk)
    (wm : ∀ x ∈ walk, x ∈ runs.flatMap Prod.snd ∧ isRow x = true) :
    ∃ route : List A, route.head? = some q ∧ route.getLast? = some X ∧
      Adjacent R route ∧ route.Nodup ∧
      (∀ x ∈ route, x ∈ runs.flatMap Prod.snd ∧ isRow x = true) ∧
      (∀ l, (true,l) ∈ runs → (∀ y ∈ walk, y ∉ l) → ∀ y ∈ route, y ∉ l) ∧
      (∀ l, (true,l) ∈ runs → ∃ p m t, l = p ++ m ++ t ∧
        ∀ y ∈ l, y ∈ route ↔ y ∈ m) := by
  classical
  let J := RunId runs
  let rows : J → List A := fun i => i.val
  have owner : ∀ x ∈ walk, ∃ i : J, x ∈ rows i := by
    intro x hx
    obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp (wm x hx).1
    have ef : c.1 = true := ((good c hc).2 x hm).symm.trans (wm x hx).2
    exact ⟨⟨c.2,by simpa [← ef] using hc⟩,hm⟩
  have qm : q ∈ walk := List.mem_reverse.mp (List.mem_of_getLast? (by simpa using wh))
  let init := Classical.choose (owner q qm)
  let f : A → J := fun x => if hx : x ∈ walk then Classical.choose (owner x hx) else init
  have fick : ∀ x ∈ walk, x ∈ rows (f x) := by
    intro x hx
    simp only [f,dif_pos hx]
    exact Classical.choose_spec (owner x hx)
  have fe := adjacent_map_mem (S := QuotientEdge rows R) f walk wa
    (fun x hx y hy h => ⟨x,fick x hx,y,fick y hy,h⟩)
  obtain ⟨ids,idh,idt,ida,idn,sub⟩ := simple_subwalk (QuotientEdge rows R) (walk.map f) (f q) (f X)
    (by simp [wh]) (by simp [we]) fe
  have each : ∀ i : J, (rows i).Nodup ∧ Adjacent R (rows i) :=
    fun i => block_properties runs Prod.snd R nd adj (true,i.val) i.property
  have dis : ∀ i j : J, i ≠ j → ∀ y ∈ rows i, y ∉ rows j := by
    intro i j ne y hi hj
    apply ne
    exact Subtype.ext (congrArg Prod.snd (identify_block runs Prod.snd nd y
      (true,i.val) i.property (true,j.val) j.property hi hj))
  obtain ⟨parts,pi,ph,pn,pa,pf,pl⟩ := lift_quotient_path rows R sym each dis ids idn ida
    (f q) (f X) q X idh idt (fick q qm) (fick X (List.mem_of_getLast? we))
  refine ⟨parts.flatMap Prod.snd,pf,pl,pa,pn,?_,?_,?_⟩
  · intro x hx
    obtain ⟨p,hp,m⟩ := List.mem_flatMap.mp hx
    have hy := interval_mem (ph p hp) m
    exact ⟨List.mem_flatMap.mpr ⟨(true,p.1.val),p.1.property,hy⟩,
      (good (true,p.1.val) p.1.property).2 x hy⟩
  · intro l hl off y hy yl
    obtain ⟨p,hp,m⟩ := List.mem_flatMap.mp hy
    have py := interval_mem (ph p hp) m
    have idm := sub p.1 (by rw [← pi]; exact List.mem_map.mpr ⟨p,hp,rfl⟩)
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp idm
    have eq' := identify_block runs Prod.snd nd y (true,p.1.val) p.1.property (true,l) hl py yl
    have lx := fick x hx
    rw [eq] at lx
    exact off x hx (by rw [← (show p.1.val = l from congrArg Prod.snd eq')]; exact lx)
  · intro l hl
    let i : J := ⟨l,hl⟩
    have identify : ∀ y ∈ l, ∀ p ∈ parts, y ∈ p.2 → p.1 = i := by
      intro y hy p hp h
      exact Classical.byContradiction fun hne => dis p.1 i hne y (interval_mem (ph p hp) h) hy
    by_cases ih : ∃ p ∈ parts, p.1 = i
    · obtain ⟨p,hp,pe⟩ := ih
      have pInt := ph p hp
      rw [pe] at pInt
      obtain ⟨pre,mid,post,e,me⟩ := pInt
      refine ⟨pre,mid,post,e,?_⟩
      intro y hy
      have cmp : y ∈ p.2 ↔ y ∈ mid := by
        rcases me with eq | eq
        · rw [eq]
        · rw [eq,List.mem_reverse]
      constructor
      · intro m
        obtain ⟨u,hu,um⟩ := List.mem_flatMap.mp m
        have ie := identify y hy u hu um
        have uniqu : (parts.map Prod.fst).Nodup := pi.symm ▸ idn
        rw [List.map_eq_flatMap] at uniqu
        have eq := identify_block parts (fun z => [z.1]) uniqu i u hu p hp
          (List.mem_singleton.mpr ie.symm) (List.mem_singleton.mpr pe.symm)
        exact cmp.mp (eq ▸ um)
      · exact fun m => List.mem_flatMap.mpr ⟨p,hp,cmp.mpr m⟩
    · refine ⟨[],[],l,rfl,?_⟩
      intro y hy
      constructor
      · intro m
        obtain ⟨u,hu,um⟩ := List.mem_flatMap.mp m
        exact (ih ⟨u,hu,identify y hy u hu um⟩).elim
      · simp

theorem reserve_runs [DecidableEq A]
    (R : A → A → Prop) (isRow : A → Bool)
    (runs : List (Bool × List A)) (route : List A) (chosen : Bool)
    (good : ∀ c ∈ runs, c.2 ≠ [] ∧ ∀ y ∈ c.2, isRow y = c.1)
    (adj : Adjacent R (runs.flatMap Prod.snd)) (nd : (runs.flatMap Prod.snd).Nodup)
    (rm : ∀ x ∈ route, isRow x = true)
    (ranges : ∀ l, (true,l) ∈ runs → ∃ p m t, l = p ++ m ++ t ∧
        ∀ y ∈ l, y ∈ route ↔ y ∈ m) :
    ∃ cs : List (ReserveChunk A), cs.flatMap ReserveChunk.input = runs.flatMap Prod.snd ∧
      cs.map ReserveChunk.rows = runs.map Prod.fst ∧
      (∀ b ∈ cs, b.Good isRow R chosen) ∧
      (∀ b ∈ cs, ∀ y, y ∈ b.saved ↔ y ∈ b.input ∧ y ∈ route) := by
  induction runs with
  | nil => exact ⟨[],rfl,rfl,by simp,by simp⟩
  | cons c runs ih =>
    have hn := List.pairwise_append.mp (show (c.2 ++ runs.flatMap Prod.snd).Nodup from nd)
    have ha := adjacent_append_parts c.2 (runs.flatMap Prod.snd) adj
    obtain ⟨cs,ce,cr,cg,cm⟩ := ih (fun d hd => good d (List.mem_cons_of_mem _ hd))
      ha.2.1 hn.2.1 (fun l hl => ranges l (List.mem_cons_of_mem _ hl))
    suffices ∃ b : ReserveChunk A, b.input = c.2 ∧ b.rows = c.1 ∧ b.Good isRow R chosen ∧
        (∀ y, y ∈ b.saved ↔ y ∈ b.input ∧ y ∈ route) by
      obtain ⟨b,bi,br,bg,bm⟩ := this
      refine ⟨b::cs,by simp [bi,ce],by simp [br,cr],?_,?_⟩
      · intro d hd
        rcases List.mem_cons.mp hd with he | hm
        · exact he.symm ▸ bg
        · exact cg d hm
      · intro d hd
        rcases List.mem_cons.mp hd with he | hm
        · exact he.symm ▸ bm
        · exact cm d hm
    have gc := good c List.mem_cons_self
    rcases c with ⟨b,l⟩
    cases b
    · refine ⟨singleChunk l,rfl,rfl,singleChunk_good l isRow R chosen gc.1 hn.1 ha.1 gc.2,?_⟩
      intro y
      refine ⟨by simp [singleChunk],?_⟩
      intro m
      have con : true = false := (rm y m.2).symm.trans (gc.2 y m.1)
      contradiction
    · obtain ⟨p,m,t,e,h⟩ := ranges l List.mem_cons_self
      subst l
      let mark : A → Bool := fun z => decide (z ∈ route)
      have hpt := List.pairwise_append.mp hn.1
      have hpm := List.pairwise_append.mp hpt.1
      refine ⟨rowChunk chosen p m t,rfl,rfl,
        reservedChunk_good isRow mark R chosen p m t hn.1 gc.1 ha.1 gc.2 ?_ ?_ ?_,?_⟩
      · intro y hy
        have notin : y ∉ route := fun hr => hpm.2.2 y hy y
          ((h y (List.mem_append_left t (List.mem_append_left m hy))).mp hr) rfl
        simp [mark,notin]
      · intro y hy
        have yes := (h y (List.mem_append_left t (List.mem_append_right p hy))).mpr hy
        simp [mark,yes]
      · intro y hy
        have notin : y ∉ route := fun hr => hpt.2.2 y
          (List.mem_append_right p ((h y (List.mem_append_right (p ++ m) hy)).mp hr)) y hy rfl
        simp [mark,notin]
      · intro y
        have mem : y ∈ m → y ∈ p ++ m ++ t := fun hy =>
          List.mem_append_left t (List.mem_append_right p hy)
        exact ⟨fun hy => ⟨mem hy,(h y (mem hy)).mpr hy⟩,fun hy => (h y hy.1).mp hy.2⟩

/-- Full free-start splicing from a RAW row walk.  The walk can repeat
    vertices and revisit runs. The algorithm chooses simple quotient routing,
    the maximal monochromatic blocks, contiguous intervals, and entrance
    tracks; none are hypotheses. The boolean 'chosen' is the forward copy.
    In particular when the endpoint is also the first row, the traversal
    starts and ends at opposite copies of that row. -/
theorem row_walk_splice [DecidableEq A]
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
      (Y = X → b = chosen) := by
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
  obtain ⟨p,pn,pa,ph,pe,pm⟩ := reservation_splice cs isRow R chosen route q X
    (b,Y) cg (cr.symm ▸ alt) (ce.symm ▸ adj) inputNo subset
    (fun x hx => (rm x hx).2) exactRows rn ra (ce.symm ▸ tl) rh re fb
  refine ⟨p,b,ph,pe,pa,pn,by rw [← ce]; exact pm,?_⟩
  intro yx
  subst X
  have hfront : (b,Y) ∈ cs.flatMap ReserveChunk.output :=
    List.mem_reverse.mp (List.mem_of_getLast? (by simpa using fb))
  have cond := ((forward_mem cs isRow R chosen cg inputNo subset _).mp hfront).2
  have yr := List.mem_of_getLast? re
  have hy := (rm Y yr).2
  change (if isRow Y then Y ∈ cs.flatMap ReserveChunk.saved → b = chosen else b = false) at cond
  rw [if_pos hy] at cond
  exact cond ((exactRows Y).mp yr)

#print axioms row_walk_splice
end Knuth

