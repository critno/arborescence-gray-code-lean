import Knuth
set_option autoImplicit false
namespace Knuth

/-!
The induction measure is the number of vertices plus an upper bound on the
number of arborescences.  The latter is not computed: the bound is witnessed by
*all* duplicate-free lists.  Each recursive image therefore needs only an
injective lift and one omitted, valid tree.  This measure is for existence,
not an implementation or a running-time claim.
-/
section
variable {α : Type}
theorem nd_cover_bound {xs ys : List α} (nd : xs.Nodup)
    (cov : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  classical
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    have nx := List.nodup_cons.mp nd
    have hx := cov x List.mem_cons_self
    have sub : ∀ z ∈ xs, z ∈ ys.erase x := by
      intro z hz
      exact (List.mem_erase_of_ne (show z ≠ x from fun h => nx.1 (h ▸ hz))).mpr
        (cov z (List.mem_cons_of_mem _ hz))
    have ht := ih nx.2 sub
    have hpos : 0 < ys.length := List.length_pos_of_mem hx
    rw [List.length_erase_of_mem hx] at ht
    simp only [List.length_cons]
    omega
end

variable {V E : Type} (G : Digraph V E) (r : V) [DecidableEq V]
def TreeBound (n : Nat) : Prop :=
  ∀ l : List (ParentMap G r), l.Nodup → (∀ t ∈ l, Valid G r t) → l.length ≤ n

def SolvesA : Prop :=
  ∀ p : List E, RootPath G r p → (∃ a : ParentMap G r, Valid G r a) →
    ∃ l, ListsAll G r p l

def SmallerA (fuel : Nat) : Prop :=
  ∀ (U F : Type) [DecidableEq U] [DecidableEq F] (D : Digraph U F) (s : U)
    (vs : List U) (n : Nat), vs.Nodup → (∀ x, x ∈ vs) →
    TreeBound D s n → vs.length + n < fuel → SolvesA D s

theorem tree_bound_pos {n : Nat} (bd : TreeBound G r n)
    (a : ParentMap G r) (ha : Valid G r a) : 0 < n := by
  have h := bd [a] (by simp) (fun q h => (List.mem_singleton.mp h).symm ▸ ha)
  exact h

theorem tree_bound_lift {U F : Type} [DecidableEq U] (D : Digraph U F) (s : U)
    {n : Nat} (bd : TreeBound G r n)
    (lift : ParentMap D s → ParentMap G r)
    (inj : ∀ a b, Valid D s a → Valid D s b → lift a = lift b → a = b)
    (safe : ∀ a, Valid D s a → Valid G r (lift a)) : TreeBound D s n := by
  intro l hn hv
  have h := bd (l.map lift)
    (nodup_map_mem l lift hn (fun a ha b hb => inj a b (hv a ha) (hv b hb)))
    (by
      intro t ht
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
      exact safe a (hv a ha))
  simpa only [List.length_map] using h

theorem tree_bound_drop {U F : Type} [DecidableEq U] (D : Digraph U F) (s : U)
    {n : Nat} (bd : TreeBound G r n)
    (lift : ParentMap D s → ParentMap G r)
    (inj : ∀ a b, Valid D s a → Valid D s b → lift a = lift b → a = b)
    (safe : ∀ a, Valid D s a → Valid G r (lift a))
    (omitted : ParentMap G r) (ov : Valid G r omitted)
    (apart : ∀ a, Valid D s a → lift a ≠ omitted) : TreeBound D s (n-1) := by
  intro l hn hv
  have h := bd (omitted :: l.map lift)
    (List.nodup_cons.mpr ⟨by
      intro hm
      obtain ⟨a,ha,he⟩ := List.mem_map.mp hm
      exact apart a (hv a ha) he,
      nodup_map_mem l lift hn (fun a ha b hb => inj a b (hv a ha) (hv b hb))⟩)
    (by
      intro t ht
      rcases List.mem_cons.mp ht with h | h
      · exact h.symm ▸ ov
      · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
        exact safe a (hv a ha))
  simp only [List.length_cons,List.length_map] at h
  omega

theorem bound_on_finite {n m : Nat} (D : Digraph (Fin (n+1)) (Fin m))
    (s : Fin (n+1)) (a : ParentMap D s) : ∃ k, TreeBound D s k := by
  let pref : (i : Fin n) → Incoming D s i := fun i => a (nonroot s i)
  obtain ⟨as, ha, _⟩ := finite_product_gray n (Incoming D s) pref
    (fun i => subtype_complete (fun e => D.head e = (nonroot s i).val) (pref i))
  refine ⟨(as.map (toParent D s)).length, ?_⟩
  intro l hn _
  apply nd_cover_bound hn
  intro t _
  exact List.mem_map.mpr ⟨fun i => t (nonroot s i), ha.2.1 _, toParent_ofParent D s t⟩

/-- The genuine induction rule for the labelled general statement. -/
theorem induction_A
    (step : ∀ (U F : Type) [DecidableEq U] [DecidableEq F] (D : Digraph U F) (s : U)
      (vs : List U) (n : Nat), vs.Nodup → (∀ x, x ∈ vs) →
      TreeBound D s n → SmallerA (vs.length+n) → SolvesA D s) : GeneralKnuth := by
  have all : ∀ fuel, SmallerA fuel := by
    intro fuel
    induction fuel using Nat.strongRecOn with
    | ind fuel ih =>
      intro U F iU iF D s vs n nd cov bd size
      exact step U F D s vs n nd cov bd (ih _ size)
  intro nv ne D s p hp exist
  obtain ⟨a,ha,_⟩ := exist
  cases nv with
  | zero => exact Fin.elim0 s
  | succ n =>
    obtain ⟨k,hk⟩ := bound_on_finite D s a
    let vs := List.finRange (n+1)
    exact all (vs.length+k+1) _ _ D s vs k (finRange_nodup _) mem_finRange hk
      (Nat.lt_succ_self _) p hp ⟨a,ha⟩

section Deletion
omit [DecidableEq V] in
theorem forgetDelete_inj (e : E) {a b : ParentMap (deleteArcGraph G e) r}
    (he : forgetDelete G r e a = forgetDelete G r e b) : a = b := by
  funext y
  exact Subtype.ext (Subtype.ext (congrArg (fun t => (t y).val) he))

omit [DecidableEq V] in
theorem walk_delete (e : E) {s t : V} {p : List E}
    (w : Walk G s t p) (no : e ∉ p) :
    ∃ p' : List {d : E // d ≠ e}, Walk (deleteArcGraph G e) s t p' ∧
      p'.map Subtype.val = p := by
  induction w with
  | nil => exact ⟨[],.nil _,rfl⟩
  | cons a w ih =>
    have ae : a ≠ e := fun eq => no (List.mem_cons.mpr (Or.inl eq.symm))
    obtain ⟨p',w',eq⟩ := ih (fun h => no (List.mem_cons_of_mem _ h))
    exact ⟨⟨a,ae⟩::p', Walk.cons (G := deleteArcGraph G e) ⟨a,ae⟩ w', by simp [eq]⟩

omit [DecidableEq V] in
theorem path_delete (e : E) {p : List E} (hp : RootPath G r p) (no : e ∉ p) :
    ∃ p' : List {d : E // d ≠ e}, RootPath (deleteArcGraph G e) r p' ∧
      p'.map Subtype.val = p := by
  obtain ⟨t,w,nd⟩ := hp
  obtain ⟨p',w',h⟩ := walk_delete G e w no
  subst p
  rw [List.map_map] at nd
  exact ⟨p',⟨t,w',nd⟩,rfl⟩

theorem deletion_smaller [DecidableEq E] (vs : List V) (n : Nat)
    (nd : vs.Nodup) (cov : ∀ x, x ∈ vs)
    (bd : TreeBound G r n) (ih : SmallerA (vs.length+n))
    (e : E) (w : ParentMap G r) (hw : Valid G r w) (used : Chosen G r w e) :
    SolvesA (deleteArcGraph G e) r := by
  have smaller := tree_bound_drop G r (deleteArcGraph G e) r bd
    (forgetDelete G r e) (fun _ _ _ _ => forgetDelete_inj G r e)
    (fun a => (valid_forget_delete_iff G r e a).mpr) w hw (by
      intro a _ eq
      obtain ⟨y,hy⟩ := used
      apply forget_avoids G r e a y
      rw [eq,hy])
  have pos := tree_bound_pos G r bd w hw
  exact ih _ _ _ _ vs (n-1) nd cov smaller (by omega)

theorem aux_smaller [DecidableEq E] (vs : List V) (n : Nat)
    (nd : vs.Nodup) (cov : ∀ x, x ∈ vs)
    (bd : TreeBound G r n) (ih : SmallerA (vs.length+n))
    (x : {x : V // x ≠ r}) (e : {e : E // G.head e = x.val})
    (he : G.tail e.val = r) (z : V)
    (w : ParentMap G r) (hw : Valid G r w) (avoids : w x ≠ e) :
    SolvesA (auxGraph G r z) x.val := by
  have smaller := tree_bound_drop G r (auxGraph G r z) x.val bd
    (fromAux G r x e z) (fun _ _ _ _ => fromAux_injective G r x e z)
    (fromAux_valid_of_valid G r x e he z) w hw (by
      intro a _ eq
      exact avoids ((congrFun eq x).symm.trans (chosen_at_fromAux G r x e z a)))
  have pos := tree_bound_pos G r bd w hw
  exact ih _ _ _ _ vs (n-1) nd cov smaller (by omega)
end Deletion

section Order
variable [DecidableEq E]
local notation "Head" => {x : V // x ≠ r}
local notation "Tree" => ParentMap G r

def DeletionOrder (x : Head) (e : {e : E // G.head e = x.val}) (Q : List Tree) : Prop :=
  Q.Nodup ∧ (∀ a, a ∈ Q ↔ Valid G r a ∧ a x ≠ e) ∧ Adjacent (Exchange G r) Q

omit [DecidableEq E] in
theorem deletion_order (x : Head) (e : {e : E // G.head e = x.val})
    (sol : SolvesA (deleteArcGraph G e.val) r)
    (p : List E) (hp : RootPath G r p) (no : e.val ∉ p)
    (w : Tree) (hw : Valid G r w) (avoids : w x ≠ e) :
    ∃ (Y : Tree) (tail : List Tree), Extends G r Y p ∧ DeletionOrder G r x e (Y::tail) := by
  obtain ⟨p',hp',peq⟩ := path_delete G r e.val hp no
  have aw := (avoids_arc_iff_at_head G r x e w).mpr avoids
  have hw' : Valid (deleteArcGraph G e.val) r (restrictDelete G r e.val w aw) :=
    (valid_forget_delete_iff G r e.val _).mp (by rw [forget_restrict]; exact hw)
  obtain ⟨_,nd,cov,adj,y,tl,rfl,first⟩ := sol p' hp' ⟨_,hw'⟩
  let forget := forgetDelete G r e.val
  refine ⟨forget y,tl.map forget,?_,?_,?_,?_⟩
  · intro d hd
    rw [← peq] at hd
    obtain ⟨d',hd',rfl⟩ := List.mem_map.mp hd
    obtain ⟨z,hz⟩ := first d' hd'
    exact ⟨z,congrArg Subtype.val hz⟩
  · exact nodup_map_mem (y::tl) forget nd (fun _ _ _ _ => forgetDelete_inj G r e.val)
  · intro a
    change a ∈ (y::tl).map forget ↔ _
    constructor
    · intro ha
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha
      exact ⟨(valid_forget_delete_iff G r e.val q).mpr ((cov q).mp hq),
        (avoids_arc_iff_at_head G r x e _).mp (forget_avoids G r e.val q)⟩
    · rintro ⟨hv,he⟩
      let b := restrictDelete G r e.val a ((avoids_arc_iff_at_head G r x e a).mpr he)
      have eq : forget b = a := forget_restrict G r e.val a _
      exact List.mem_map.mpr ⟨b,(cov b).mpr
        ((valid_forget_delete_iff G r e.val b).mp (by change Valid G r (forget b); rw [eq]; exact hv)),eq⟩
  · exact adjacent_map forget (fun a b => (exchange_forget_delete_iff G r e.val a b).mpr)
      (y::tl) adj

def Seam (x : Head) (e f : {e : E // G.head e = x.val}) (X : Tree) : Prop :=
  let H := auxGraph G r (G.tail f.val)
  Valid G r X ∧ X x = f ∧
  ∃ (s : ParentMap H x.val) (l : List (ParentMap H x.val)),
    (s :: l).Nodup ∧ (∀ t, t ∈ s::l ↔ Valid H x.val t) ∧
    Adjacent (Exchange H x.val) (s::l) ∧
    Exchange G r (replace G r X x e) (fromAux G r x e (G.tail f.val) s)

omit [DecidableEq E] in
theorem seam_choose (x : Head) (e f : {e : E // G.head e = x.val})
    (he : G.tail e.val = r) (sol : SolvesA (auxGraph G r (G.tail f.val)) x.val)
    (live : ∃ b, Valid (auxGraph G r (G.tail f.val)) x.val b)
    (t : Tree) (tx : t x = f)
    (B : List E) (w : Walk G r (G.tail f.val) B)
    (simple : (B.map G.tail ++ [G.tail f.val]).Nodup)
    (sel : Extends G r t B) :
    ∃ X, Seam G r x e f X ∧ Extends G r X B := by
  rw [walk_vertices G w] at simple
  obtain ⟨p,hp,can⟩ := seam_for_row_reference G r x e f he B w simple t tx sel live
  obtain ⟨_,nd,cov,adj,s,l,rfl,first⟩ := sol p hp live
  obtain ⟨X,hx,hf,ref,edge⟩ := can s ((cov s).mp List.mem_cons_self) first
  exact ⟨X,⟨hx,hf,s,l,nd,cov,adj,exchange_symm G r edge⟩,ref⟩

omit [DecidableEq E] in
theorem seam_exists (x : Head) (e f : {e : E // G.head e = x.val})
    (he : G.tail e.val = r) (sol : SolvesA (auxGraph G r (G.tail f.val)) x.val)
    (live : ∃ b, Valid (auxGraph G r (G.tail f.val)) x.val b)
    (t : Tree) (ht : Valid G r t) (tx : t x = f) :
    ∃ X, Seam G r x e f X := by
  obtain ⟨B,w,sel,simple⟩ := selected_root_path G r t ht (G.tail f.val)
  obtain ⟨X,hx,_⟩ := seam_choose G r x e f he sol live t tx B w simple sel
  exact ⟨X,hx⟩

theorem row_walk_exists (vs : List V) (nd : vs.Nodup) (cov : ∀ z, z ∈ vs)
    (x : Head) (f : {e : E // G.head e = x.val}) (a b : Tree)
    (ha : Valid G r a) (hb : Valid G r b) (af : a x = f) (bf : b x = f) :
    ∃ l, l.head? = some a ∧ l.getLast? = some b ∧ Adjacent (Exchange G r) l ∧
      ∀ t ∈ l, Valid G r t ∧ t x = f := by
  let heads := select (fun y => y ≠ r) vs
  have hh : ∀ z : Head, z ∈ heads :=
    fun z => (mem_select (fun y => y ≠ r) vs z).mpr (cov _)
  obtain ⟨l,hd,tl,adj,_,sel⟩ := exchange_path_hamming G r heads
    (nodup_select _ _ nd) hh a b ha hb
  refine ⟨l,hd,tl,adj,?_⟩
  intro t ht
  have ⟨v,cl⟩ := sel t ht
  exact ⟨v,(cl x).elim (fun h => h.trans af) (fun h => h.trans bf)⟩

end Order
end Knuth
#print axioms Knuth.induction_A
#print axioms Knuth.deletion_smaller
#print axioms Knuth.aux_smaller
#print axioms Knuth.deletion_order
#print axioms Knuth.seam_choose
#print axioms Knuth.row_walk_exists
