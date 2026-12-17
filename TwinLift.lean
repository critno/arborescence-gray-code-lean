import TwinSplice
set_option autoImplicit false
namespace Knuth.Twins
open Frontier
universe u v
variable {A : Type u} {I : Type v} {R : A → A → Prop} {S U : List A}

theorem pair_portions (rows : I → List A) (p q : List (I × List A))
    (dis : ∀ i j, i ≠ j → ∀ y ∈ rows i, y ∉ rows j)
    (ip : ∀ c ∈ p, IntervalRoute (rows c.1) c.2)
    (iq : ∀ c ∈ q, IntervalRoute (rows c.1) c.2)
    (un : ((p ++ q).map Prod.fst).Nodup) :
    Apart (p.flatMap Prod.snd) (q.flatMap Prod.snd) ∧
    ∀ i, ∃ v, IntervalRoute (rows i) v ∧
      (∀ y ∈ rows i, y ∈ p.flatMap Prod.snd ++ q.flatMap Prod.snd ↔ y ∈ v) ∧
      ((∃ a b, p.flatMap Prod.snd = a ++ v ++ b) ∨
       (∃ a b, q.flatMap Prod.snd = a ++ v ++ b)) := by
  classical
  have all : ∀ c ∈ p ++ q, IntervalRoute (rows c.1) c.2 :=
    fun c hc => (List.mem_append.mp hc).elim (ip c) (iq c)
  have id : ∀ c ∈ p ++ q, ∀ d ∈ p ++ q, c.1 = d.1 → c = d := by
    rw [List.map_eq_flatMap] at un
    exact fun c hc d hd e => identify_block _ _ un c.1 c hc d hd
      List.mem_cons_self (List.mem_singleton.mpr e)
  have physical : ∀ (l : List (I × List A)) (c : I × List A), c ∈ l →
      ∃ a b, l.flatMap Prod.snd = a ++ c.2 ++ b := by
    intro l c hc
    obtain ⟨pre,post,e⟩ := split_point c l hc
    subst l
    exact ⟨pre.flatMap Prod.snd,post.flatMap Prod.snd,by simp [List.append_assoc]⟩
  constructor
  · intro y yp yq
    obtain ⟨c,hc,mc⟩ := List.mem_flatMap.mp yp
    obtain ⟨d,hd,md⟩ := List.mem_flatMap.mp yq
    rw [List.map_append,List.Nodup,List.pairwise_append] at un
    have ne : c.1 ≠ d.1 := un.2.2 _ (List.mem_map.mpr ⟨c,hc,rfl⟩) _ (List.mem_map.mpr ⟨d,hd,rfl⟩)
    exact dis _ _ ne y (interval_mem (ip c hc) mc) (interval_mem (iq d hd) md)
  · intro i
    have find : ∀ y ∈ rows i, y ∈ p.flatMap Prod.snd ++ q.flatMap Prod.snd →
        ∃ c ∈ p ++ q, c.1 = i ∧ y ∈ c.2 := by
      intro y hy hm
      rw [← List.flatMap_append] at hm
      obtain ⟨c,hc,mc⟩ := List.mem_flatMap.mp hm
      exact ⟨c,hc,Classical.byContradiction
        (fun ne => dis _ _ ne _ (interval_mem (all c hc) mc) hy),mc⟩
    by_cases h : ∃ c ∈ p ++ q, c.1 = i
    · obtain ⟨c,hc,e⟩ := h
      refine ⟨c.2,e ▸ all c hc,?_,?_⟩
      · intro y hy
        constructor
        · intro m
          obtain ⟨d,hd,he,md⟩ := find y hy m
          have eq := id d hd c hc (he.trans e.symm)
          subst d;exact md
        · intro m
          rw [← List.flatMap_append]
          exact List.mem_flatMap.mpr ⟨c,hc,m⟩
      · exact (List.mem_append.mp hc).imp (physical p c) (physical q c)
    · refine ⟨[],⟨[],[],rows i,rfl,Or.inl rfl⟩,?_,Or.inl ⟨[],p.flatMap Prod.snd,rfl⟩⟩
      intro y hy
      constructor
      · intro m
        obtain ⟨c,hc,e,_⟩ := find y hy m
        exact (h ⟨c,hc,e⟩).elim
      · simp

/-- Atoms are singleton first-segment entries and entire external runs.
    The tuple flag leaves single states in the physical traversal, but
    excludes them from the row graph. -/
def atoms (S : List A) (runs : List (Bool × List A)) : List (Bool × List A) :=
  S.map (fun x => (true,[x])) ++ runs

theorem atoms_cover (S : List A) (runs : List (Bool × List A)) :
    (atoms S runs).flatMap Prod.snd = S ++ runs.flatMap Prod.snd := by
  simp [atoms,List.flatMap_map,Function.comp_def]

theorem atoms_rows (isRow : A → Bool) (S : List A) (runs : List (Bool × List A))
    (sr : ∀ y ∈ S, isRow y = true)
    (good : ∀ k ∈ runs, k.2 ≠ [] ∧ ∀ y ∈ k.2, isRow y = k.1)
    (c : Bool × List A) (hc : c ∈ atoms S runs) :
    c.2 ≠ [] ∧ ∀ y ∈ c.2, isRow y = c.1 := by
  rcases List.mem_append.mp hc with first | rest
  · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp first
    simp [sr y hy]
  · exact good _ rest

abbrev Id (S : List A) (runs : List (Bool × List A)) := RunId (atoms S runs)
def fiber {S : List A} {runs : List (Bool × List A)} (i : Id S runs) : List A := i.val

theorem atom_pair_splice [DecidableEq A]
    (R : A → A → Prop) (sym : ∀ x y, R x y → R y x) (isRow : A → Bool)
    (S : List A) (runs : List (Bool × List A))
    (Y M first Z X W : A) (b c : Bool)
    (sh : S.head? = some Y) (sm : S.getLast? = some M)
    (sr : ∀ y ∈ S, isRow y = true)
    (good : ∀ k ∈ runs, k.2 ≠ [] ∧ ∀ y ∈ k.2, isRow y = k.1)
    (alt : Adjacent Ne (runs.map Prod.fst))
    (th : (runs.flatMap Prod.snd).head? = some first) (sf : isRow first = false)
    (tz : (runs.flatMap Prod.snd).getLast? = some Z)
    (adj : Adjacent R (S ++ runs.flatMap Prod.snd))
    (nd : (S ++ runs.flatMap Prod.snd).Nodup)
    (start : X = Y ∨ W = Y)
    (i j k l : Id S runs) (ix : X ∈ fiber i) (jm : M ∈ fiber j)
    (kw : W ∈ fiber k) (lz : Z ∈ fiber l)
    (p q : List (Id S runs)) (pp : Trip (QuotientEdge fiber R) i j p)
    (qq : Trip (QuotientEdge fiber R) k l q) (pn : p.Nodup) (qn : q.Nodup) (apart : Apart p q) :
    ∃ L : List (Bool × A), Trip (SegmentMove isRow R) (b,X) (c,W) L ∧ L.Nodup ∧
      ∀ a, a ∈ L ↔ a.2 ∈ S ++ runs.flatMap Prod.snd ∧ (a.1 = true → isRow a.2 = true) := by
  let B := atoms S runs
  have bn : (B.flatMap Prod.snd).Nodup := (atoms_cover S runs).symm ▸ nd
  have ba : Adjacent R (B.flatMap Prod.snd) := (atoms_cover S runs).symm ▸ adj
  have each : ∀ v : Id S runs, (fiber v).Nodup ∧ Adjacent R (fiber v) :=
    fun v => block_properties B Prod.snd R bn ba (true,v.val) v.property
  have dis : ∀ u v : Id S runs, u ≠ v → ∀ y ∈ fiber u, y ∉ fiber v := by
    intro u v ne y hu hv
    apply ne
    exact Subtype.ext (congrArg Prod.snd (identify_block B Prod.snd bn y
      (true,u.val) u.property (true,v.val) v.property hu hv))
  obtain ⟨P,ep,ip,np,ap,hp,tp⟩ := lift_quotient_path fiber R sym each dis p pn pp.adj
    i j X M pp.start pp.finish ix jm
  obtain ⟨Q,eq,iq,nq,aq,hq,tq⟩ := lift_quotient_path fiber R sym each dis q qn qq.adj
    k l W Z qq.start qq.finish kw lz
  have un : ((P ++ Q).map Prod.fst).Nodup := by
    rw [List.map_append,ep,eq,List.Nodup,List.pairwise_append]
    exact ⟨pn,qn,fun u hu v hv e => apart u hu (e.symm ▸ hv)⟩
  obtain ⟨off,parts⟩ := pair_portions fiber P Q dis ip iq un
  have pTrip : Trip R X M (P.flatMap Prod.snd) := ⟨hp,tp,ap⟩
  have qTrip : Trip R W Z (Q.flatMap Prod.snd) := ⟨hq,tq,aq⟩
  refine splice_two_physical R sym isRow S runs _ _ Y M first Z X W b c
    sh sm sr good alt th sf tz adj nd pTrip qTrip np nq off ?_ ?_ ?_
  · rcases start with h | h
    · subst X; exact List.mem_append_left _ pTrip.first
    · subst W; exact List.mem_append_right _ qTrip.first
  · intro y hy
    rw [← List.flatMap_append] at hy
    obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hy
    have atFiber := interval_mem ((List.mem_append.mp ha).elim (ip a) (iq a)) hm
    rw [← atoms_cover]
    exact ⟨List.mem_flatMap.mpr ⟨(true,a.1.val),a.1.property,atFiber⟩,
      (atoms_rows isRow S runs sr good _ a.1.property).2 y atFiber⟩
  · intro L hL
    exact parts ⟨L,List.mem_append_right _ hL⟩

#print axioms atom_pair_splice
end Knuth.Twins

