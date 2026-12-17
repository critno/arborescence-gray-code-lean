import RefDelete

set_option autoImplicit false
namespace Knuth.Reference
variable {V E : Type} (G : Digraph V E) (r : V) [DecidableEq V]
local notation "Head" => {y : V // y ≠ r}
local notation "Tree" => ParentMap G r
variable (p : ParentMap G r) (x : {y : V // y ≠ r}) (e : {d : E // G.head d = x.val})
local notation "z₀" => G.tail (Subtype.val (p x))
local notation "H" => auxGraph G r z₀
local notation "small" => ParentMap H x.val
local notation "tiny" => {y : V // y ≠ x.val}
local notation "P" => toAux G r x.val z₀ p
local notation "up" => fromAux G r x e z₀


theorem no_aux_gray [DecidableEq E]
    (x : {x : V // x ≠ r}) (f e : {e : E // G.head e = x.val})
    (hfe : f ≠ e) (he : G.tail e.val = r)
    (a : ParentMap G r) (rest : List (ParentMap G r))
    (uq : (a :: rest).Nodup)
    (covers : ∀ q, q ∈ a :: rest ↔ Valid G r q ∧ q x ≠ e)
    (steps : Adjacent (Exchange G r) (a :: rest))
    (noAux : ∀ q : ParentMap G r, Valid G r q → q x = e →
      Valid G r (replace G r q x f)) :
    GrayFrom G r a := by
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
      · exact valid_replace_root G r t x e he (((covers t).mp hold).1)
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
    exact hp

theorem aux_valid (rt : G.tail e.val = r) (b : small) (hb : Valid H x.val b) :
    Valid G r (up b) := by
  apply ((aux_valid_iff_branch G r x e rt z₀ _ (chosen_at_fromAux G r x e z₀ b)).mp ?_).1
  rw [to_from_aux]
  exact hb

theorem no_rows_gray (rt : G.tail e.val = r) (ne : e ≠ p x)
    (empty : ¬ ∃ t : Tree, Valid G r t ∧ t x ≠ e)
    (b : small) (gb : GrayFrom H x.val b) : GrayFrom G r (up b) := by
  obtain ⟨l,nd,cov,adj,hd⟩ := gb
  refine ⟨l.map up,nodup_map_mem l up nd ?_,?_,
    adjacent_map up (fromAux_exchange G r x e z₀) _ adj,by rw [List.head?_map,hd]; rfl⟩
  · intro i _ j _ eq
    have h := congrArg (toAux G r x.val z₀) eq
    rw [to_from_aux,to_from_aux] at h
    exact h
  · intro t
    constructor
    · intro ht
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
      exact aux_valid G r p x e rt a ((cov a).mp ha)
    · intro ht
      have eq : t x = e := Classical.byContradiction (fun n => empty ⟨t,ht,n⟩)
      have val : Valid H x.val (toAux G r x.val z₀ t) := by
        apply Classical.byContradiction
        intro bad
        have h := (e_tree_row_iff_not_aux G r x e (p x) rt t ht eq).mpr bad
        exact empty ⟨_,h,fun q => ne (q.symm.trans (replace_at G r t x _))⟩
      exact List.mem_map.mpr ⟨_,(cov _).mpr val,from_to_aux G r x e z₀ t eq⟩

theorem rows_combine [DecidableEq E] (rt : G.tail e.val = r)
    (ne : e ≠ p x) (inj : Injective G r p) (two : Binary G r p)
    (vs xs : List V) (nd : vs.Nodup) (cov : ∀ y, y ∈ vs)
    (bd : Budget G r p xs) (ih : Smaller (vs.length + xs.length))
    (row : ∃ t : Tree, Valid G r t ∧ t x ≠ e)
    (ready : (∃ b, Valid H x.val b) → ∃ X, Seam G r x e (p x) X ∧ Faithful G r p X) :
    Solve G r p := by
  intro _ s mark
  obtain ⟨Y,tl,ord,fy,my⟩ := base_order G r p x e ne rt inj two vs xs nd cov bd ih row s mark
  refine ⟨Y,?_,fy,my⟩
  by_cases h : ∃ b, Valid H x.val b
  · obtain ⟨X,seam,fx⟩ := ready h
    have hy := ((ord.2.1 Y).mp List.mem_cons_self).1
    have both : ∀ d : {d : E // G.head d = x.val}, d = e ∨ d = p x :=
      fun d => by by_cases q : d = p x; exact Or.inr q; exact Or.inl (two x d e q ne)
    have ev := parity G r two hy seam.1 fy fx (select (fun u => u ≠ r) vs)
      (nodup_select _ _ nd) (fun i => (mem_select _ _ i).mpr (cov _))
    exact binary_seam_works G r vs nd cov x e (p x) (Ne.symm ne) rt _ ord Y X rfl both seam ev
  · exact no_aux_gray G r x (p x) e (Ne.symm ne) rt Y tl ord.1 ord.2.1 ord.2.2
      (noAux_condition_of_empty G r x e (p x) rt h)

end Knuth.Reference
#print axioms Knuth.Reference.rows_combine

