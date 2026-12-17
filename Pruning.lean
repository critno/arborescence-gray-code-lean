import Forced
set_option autoImplicit false
namespace Knuth
variable {V E : Type} (G : Digraph V E) (r : V) [DecidableEq V] [DecidableEq E]
local notation "Tree" => ParentMap G r
local notation "Head" => {y : V // y ≠ r}

/-- Duplicate an interchangeable incoming label. Equivalence is checked
    only among valid trees bearing one of the labels. -/
theorem interchangeable_lists_all
    (x : {x : V // x ≠ r}) (f e : {e : E // G.head e = x.val})
    (hfe : f ≠ e) (he : ∀ t : Tree, Valid G r t → t x = f → Valid G r (replace G r t x e)) (path : List E)
    (a : ParentMap G r) (rest : List (ParentMap G r))
    (first : Extends G r a path)
    (uq : (a :: rest).Nodup)
    (covers : ∀ q, q ∈ a :: rest ↔ Valid G r q ∧ q x ≠ e)
    (steps : Adjacent (Exchange G r) (a :: rest))
    (noAux : ∀ q : ParentMap G r, Valid G r q → q x = e →
      Valid G r (replace G r q x f)) :
    ∃ l, ListsAll G r path l := by
  let p := segmentLift (rowFlag G r x f) false (a :: rest)
  let lift := origTrack G r x e
  have old : ∀ q ∈ a :: rest, q x ≠ e := fun q hq => ((covers q).mp hq).2
  refine ⟨p.map lift, ?_, ?_, ?_, ?_⟩
  · exact nodup_map_mem p lift (nodup_segmentLift _ _ _ uq)
        (fun _ hq _ hr hh => origTrack_inj_on_segment G r x f e (a :: rest) old hq hr hh)
  · intro q
    constructor
    · intro hq
      obtain ⟨⟨b, t⟩, ht, rfl⟩ := List.mem_map.mp hq
      have hold := ((mem_segmentLift _ _ _ _).mp ht).1
      cases b
      · exact ((covers t).mp hold).1
      · exact he t ((covers t).mp hold).1 ((rowFlag_iff G r x f t).mp
          (((mem_segmentLift _ _ _ _).mp ht).2 rfl))
    · intro valid
      by_cases hex : q x = e
      · let z := replace G r q x f
        have hx : z x = f := replace_at G r q x f
        have hz : z ∈ a :: rest := (covers z).mpr
          ⟨noAux q valid hex, fun h => hfe (hx.symm.trans h)⟩
        have hm : (true, z) ∈ p := (mem_segmentLift _ _ _ _).mpr
          ⟨hz, fun _ => (rowFlag_iff G r x f z).mpr hx⟩
        apply List.mem_map.mpr
        refine ⟨(true, z), hm, ?_⟩
        change replace G r (replace G r q x f) x e = q
        rw [← hex]
        exact replace_restore G r q x f
      · have hq : q ∈ a :: rest := (covers q).mpr ⟨valid, hex⟩
        exact List.mem_map.mpr
          ⟨(false, q), (mem_segmentLift _ _ _ _).mpr ⟨hq, by simp⟩, rfl⟩
  · refine adjacent_map_mem lift p (adjacent_segmentLift _ _ _ _ steps) ?_
    intro b hb c hc hh
    have hb := (mem_segmentLift _ _ _ _).mp hb
    have hc := (mem_segmentLift _ _ _ _).mp hc
    exact origTrack_move G r x f e b c hb.2 hc.2 (old b.2 hb.1) (old c.2 hc.1) hh
  · have hp : (p.map lift).head? = some a := by
      rw [List.head?_map]
      change Option.map lift (segmentLift (rowFlag G r x f) false (a :: rest)).head? =
        some a
      rw [segmentLift_head]
      cases h : rowFlag G r x f a <;> simp [h, lift, origTrack]
    cases eq : p.map lift with
    | nil => rw [eq] at hp; contradiction
    | cons y ys =>
        rw [eq] at hp
        change some y = some a at hp
        have hya := Option.some.inj hp
        subst y
        exact ⟨a, ys, rfl, first⟩



omit [DecidableEq E] in
theorem parallel_replace (x : Head) (e f : {d : E // G.head d = x.val})
    (same : G.tail e.val = G.tail f.val) (a : Tree) (ha : Valid G r a) (af : a x = f) :
    Valid G r (replace G r a x e) := by
  have hv : Valid G r (replace G r a x f) := by
    have hh : replace G r a x f = a := by
      funext y
      by_cases hy : y = x
      · subst y; rw [replace_at,af]
      · exact replace_away G r a x f y hy
    rw [hh]; exact ha
  apply (valid_replace_iff_avoid G r a x e ha).mpr
  rw [same]
  exact (valid_replace_iff_avoid G r a x f ha).mp hv

theorem A_step_parallel (vs : List V) (n : Nat)
    (nd : vs.Nodup) (cov : ∀ y, y ∈ vs) (bd : TreeBound G r n) (ih : SmallerA (vs.length+n))
    (x : Head) (e f : {d : E // G.head d = x.val}) (ne : e ≠ f)
    (same : G.tail e.val = G.tail f.val) (a : Tree) (ha : Valid G r a) (ae : a x = e) :
    SolvesA G r := by
  let b := replace G r a x f
  have hv : Valid G r b := parallel_replace G r x f e same.symm a ha ae
  have bf : b x = f := replace_at G r a x f
  intro p hp _
  by_cases no : e.val ∉ p
  · have D := deletion_smaller G r vs n nd cov bd ih e.val a ha (chosen_of_arc_at G r a x e ae)
    obtain ⟨Y,tl,first,base⟩ := deletion_order G r x e D p hp no b hv (fun h => ne (h.symm.trans bf))
    exact interchangeable_lists_all G r x f e (Ne.symm ne) (parallel_replace G r x e f same)
      p Y tl first base.1 base.2.1 base.2.2 (parallel_replace G r x f e same.symm)
  · have no' : f.val ∉ p := by
      intro m
      obtain ⟨w,_,sel⟩ := feasible_root_path G r a ha p hp
      have we := chosen_identify G r w x (sel e.val (Classical.byContradiction no)) e.property
      have wf := chosen_identify G r w x (sel f.val m) f.property
      exact ne (Subtype.ext (we.symm.trans wf))
    have D := deletion_smaller G r vs n nd cov bd ih f.val b hv (chosen_of_arc_at G r b x f bf)
    obtain ⟨Y,tl,first,base⟩ := deletion_order G r x f D p hp no' a ha (fun h => ne (ae.symm.trans h))
    exact interchangeable_lists_all G r x e f ne (parallel_replace G r x f e same.symm)
      p Y tl first base.1 base.2.1 base.2.2 (parallel_replace G r x e f same)

namespace Prune
variable (keep : E → Prop)
def D : Digraph V {d // keep d} :=
  ⟨fun a => G.tail a.val,fun a => G.head a.val⟩

local notation "small" => ParentMap (D G keep) r
def lift (b : small) : Tree := fun x => ⟨(b x).val.val,(b x).property⟩
def retained (a : Tree) : Prop := ∀ x, keep (a x).val
def proj (a : Tree) (ok : retained G r keep a) : small :=
  fun x => ⟨⟨(a x).val,ok x⟩,(a x).property⟩

omit [DecidableEq E] [DecidableEq V] in
theorem lift_inj {a b : small} (h : lift G r keep a = lift G r keep b) : a = b := by
  funext x
  exact Subtype.ext (Subtype.ext (congrArg (fun t => (t x).val) h))
omit [DecidableEq E] [DecidableEq V] in
theorem lift_proj (a : Tree) (ok : retained G r keep a) :
    lift G r keep (proj G r keep a ok) = a := by
  funext x
  exact Subtype.ext rfl
omit [DecidableEq E] [DecidableEq V] in
theorem lift_retains (b : small) : retained G r keep (lift G r keep b) :=
  fun x => (b x).val.property

omit [DecidableEq E] in
theorem lift_valid (b : small) : Valid G r (lift G r keep b) ↔ Valid (D G keep) r b := by
  rw [valid_iff_reach,valid_iff_reach]
  constructor
  · intro h y
    have hy := h y
    induction hy with
    | root => exact .root
    | step z _ ih => exact .step z ih
  · intro h y
    have hy := h y
    induction hy with
    | root => exact .root
    | step z _ ih => exact .step z ih

omit [DecidableEq E] [DecidableEq V] in
theorem lift_flip (a b : small) : Exchange G r (lift G r keep a) (lift G r keep b) ↔
    Exchange (D G keep) r a b := by
  constructor
  · rintro ⟨x,h,d⟩
    exact ⟨x,fun eq => h (congrArg (fun d : {d // keep d} => d.val) eq),fun y ne => Subtype.ext (d y ne)⟩
  · rintro ⟨x,h,d⟩
    exact ⟨x,fun eq => h (Subtype.ext eq),fun y ne => congrArg (fun d : {d // keep d} => d.val) (d y ne)⟩

omit [DecidableEq E] [DecidableEq V] in
theorem project_walk {s t : V} {p : List E} (w : Walk G s t p) (ok : ∀ d ∈ p, keep d) :
    ∃ p' : List {d // keep d}, Walk (D G keep) s t p' ∧ p'.map Subtype.val = p := by
  induction w with
  | nil => exact ⟨[],.nil _,rfl⟩
  | cons a w ih =>
    obtain ⟨p',w',eq⟩ := ih (fun h hh => ok h (List.mem_cons_of_mem _ hh))
    let b : {d // keep d} := ⟨a,ok a List.mem_cons_self⟩
    exact ⟨b::p', Walk.cons (G := D G keep) b w', by simp [eq,b]⟩

omit [DecidableEq E] in
theorem project_live (a : Tree) (hv : Valid G r a) (ok : retained G r keep a) :
    Valid (D G keep) r (proj G r keep a ok) :=
  (lift_valid G r keep _).mp (by rw [lift_proj]; exact hv)

omit [DecidableEq E] in
theorem restrict_order (sol : SolvesA (D G keep) r)
    (p : List E) (hp : RootPath G r p) (ok : ∀ d ∈ p, keep d)
    (a : Tree) (hv : Valid G r a) (ha : retained G r keep a) :
    ∃ (y : Tree) (tl : List Tree), Extends G r y p ∧ (y::tl).Nodup ∧
      (∀ v, v ∈ y::tl ↔ Valid G r v ∧ retained G r keep v) ∧ Adjacent (Exchange G r) (y::tl) := by
  obtain ⟨t,w,hn⟩ := hp
  obtain ⟨p',wp,eq⟩ := project_walk G keep w ok
  subst p
  rw [List.map_map] at hn
  obtain ⟨_,nd,cov,adj,z,zs,rfl,first⟩ := sol p' ⟨t,wp,hn⟩ ⟨_,project_live G r keep a hv ha⟩
  refine ⟨lift G r keep z,zs.map (lift G r keep),?_,
    nodup_map_mem (z::zs) _ nd (fun _ _ _ _ => lift_inj G r keep),?_,
    adjacent_map _ (fun a b => (lift_flip G r keep a b).mpr) _ adj⟩
  · intro d hd
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hd
    obtain ⟨u,hu⟩ := first v hv
    exact ⟨u,congrArg Subtype.val hu⟩
  · intro v
    change v ∈ (z::zs).map (lift G r keep) ↔ _
    constructor
    · intro m
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp m
      exact ⟨(lift_valid G r keep q).mpr ((cov q).mp hq),lift_retains G r keep q⟩
    · rintro ⟨live,ret⟩
      exact List.mem_map.mpr ⟨_,(cov _).mpr (project_live G r keep v live ret),lift_proj G r keep v ret⟩

omit [DecidableEq E] in
theorem preserves_A (sol : SolvesA (D G keep) r)
    (safe : ∀ a : Tree, Valid G r a → retained G r keep a) : SolvesA G r := by
  rintro p hp ⟨w,hw⟩
  obtain ⟨t,ht,sel⟩ := feasible_root_path G r w hw p hp
  have ok : ∀ d ∈ p, keep d := by
    intro d hd
    obtain ⟨x,rfl⟩ := sel d hd
    exact safe t ht x
  obtain ⟨y,tl,first,nd,cov,adj⟩ := restrict_order G r keep sol p hp ok t ht (safe t ht)
  refine ⟨y::tl,nd,?_,adj,y,tl,rfl,first⟩
  intro v
  exact (cov v).trans ⟨And.left,fun h => ⟨h,safe v h⟩⟩

end Prune
def Used (d : E) : Prop := ∃ t : Tree, Valid G r t ∧ Chosen G r t d

structure Reduced : Prop where
  used : ∀ d : E, Used G r d
  simple : ∀ (x : Head) (e f : {d : E // G.head d = x.val}),
    G.tail e.val = G.tail f.val → e = f
  mobile : ∀ (x : Head) (e : {d : E // G.head d = x.val}), ∃ a : Tree, Valid G r a ∧ a x ≠ e

omit [DecidableEq E] in
theorem reduced_parent (red : Reduced G r) (x : Head)
    (e : {d : E // G.head d = x.val}) : ∃ a : Tree, Valid G r a ∧ a x = e := by
  obtain ⟨a,ha,ch⟩ := red.used e.val
  exact ⟨a,ha,Subtype.ext (chosen_identify G r a x ch e.property)⟩

omit [DecidableEq E] in
theorem reduced_ne (red : Reduced G r) (d : E) :
    G.head d ≠ r ∧ G.head d ≠ G.tail d := by
  obtain ⟨a,ha,ch⟩ := red.used d
  refine ⟨chosen_head_ne G r a ch,?_⟩
  obtain ⟨x,rfl⟩ := ch
  rw [(a x).property]
  exact Ne.symm (no_chosen_loop G r a ha x)

omit [DecidableEq E] in
theorem used_pruning :
    ∀ d : {d : E // Used G r d}, Used (Prune.D G (Used G r)) r d := by
  intro d
  obtain ⟨a,ha,x,hx⟩ := d.property
  have ok : Prune.retained G r (Used G r) a := fun y => ⟨a,ha,y,rfl⟩
  exact ⟨_,Prune.project_live G r (Used G r) a ha ok,x,Subtype.ext hx⟩

theorem reduce_used (vs : List V) (n : Nat) (nd : vs.Nodup) (cov : ∀ y, y ∈ vs)
    (bd : TreeBound G r n) (ih : SmallerA (vs.length+n))
    (used : ∀ d : E, Used G r d) (main : Reduced G r → SolvesA G r) : SolvesA G r := by
  classical
  by_cases par : ∃ (x : Head) (e f : {d : E // G.head d = x.val}), e ≠ f ∧
      G.tail e.val = G.tail f.val
  · obtain ⟨x,e,f,ne,same⟩ := par
    obtain ⟨a,ha,ch⟩ := used e.val
    exact A_step_parallel G r vs n nd cov bd ih x e f ne same a ha
      (Subtype.ext (chosen_identify G r a x ch e.property))
  by_cases fix : ∃ (x : Head) (e : {d : E // G.head d = x.val}),
      ∀ a : Tree, Valid G r a → a x = e
  · obtain ⟨x,e,h⟩ := fix
    exact A_step_forced G r vs n nd cov bd ih x e h
  apply main
  refine ⟨used,?_,?_⟩
  · intro x e f h
    exact Classical.byContradiction (fun ne => par ⟨x,e,f,ne,h⟩)
  · intro x e
    apply Classical.byContradiction
    intro hn
    exact fix ⟨x,e,fun a ha => Classical.byContradiction (fun ne => hn ⟨a,ha,ne⟩)⟩

/-- Suffices to handle reduced instances. The pruning graph reuses the
    same size bound (not a circular invocation of the induction hypothesis).
    Parallel and forced reductions each decrease the measure strictly. -/
theorem induction_reduced
    (step : ∀ (U F : Type) [DecidableEq U] [DecidableEq F] (D : Digraph U F) (s : U)
      (vs : List U) (n : Nat), vs.Nodup → (∀ x, x ∈ vs) →
      TreeBound D s n → SmallerA (vs.length+n) → Reduced D s → SolvesA D s) :
    GeneralKnuth := by
  apply induction_A
  intro U F iU iF D s vs n nd cov bd ih
  classical
  let keep := Used D s
  have bound : TreeBound (Prune.D D keep) s n := tree_bound_lift D s (Prune.D D keep) s bd
    (Prune.lift D s keep) (fun _ _ _ _ => Prune.lift_inj D s keep)
    (fun b => (Prune.lift_valid D s keep b).mpr)
  apply Prune.preserves_A D s keep
  · exact reduce_used _ s vs n nd cov bound ih (used_pruning D s)
      (step _ _ _ s vs n nd cov bound ih)
  · exact fun a ha x => ⟨a,ha,x,rfl⟩

end Knuth
#print axioms Knuth.A_step_parallel
#print axioms Knuth.Prune.preserves_A
#print axioms Knuth.Prune.restrict_order
#print axioms Knuth.induction_reduced
