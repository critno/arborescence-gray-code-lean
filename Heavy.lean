import Across
set_option autoImplicit false
namespace Knuth
variable {V E : Type} (G : Digraph V E) (r : V) [DecidableEq V] [DecidableEq E]
local notation "Tree" => ParentMap G r
local notation "Head" => {y : V // y ≠ r}


/-- The prefix before and including the chosen root neighbour x is fixed
    as soon as some later head has at least three labels. -/
def Locked (x : Head) (f : {d : E // G.head d = x.val}) (Y : Tree) : Prop :=
  ∀ t, Fibre G r x f t → ∀ i : Head, Below G r Y i.val x.val → t i = Y i

def Heavy (Y : Tree) (x : Head) : Prop :=
  ∃ h : Head, ¬Below G r Y h.val x.val ∧ Rich G r h

variable {vs : List V} {n : Nat} {p : List E} {x : {y : V // y ≠ r}}
variable {e f : {d : E // G.head d = x.val}} {Q : List (ParentMap G r)} {Y q : ParentMap G r}
namespace FailureSplit
variable (B : FailureSplit G r vs n p x e f Q Y q)
include B

omit [DecidableEq E] in
theorem late_usable (h : Head) (late : ¬Below G r Y h.val x.val) : TailUsable G r x f h := by
  obtain ⟨l,w,sel,_⟩ := selected_root_path G r Y (B.valid_first G r) x.val
  have hx := on_selected_walk G r Y x w sel .refl
  have off : h.val ∉ l.map G.head := fun m => late (path_heads_above G r Y w sel h m)
  intro g
  obtain ⟨t,v,k,eq⟩ := outside_label_usable G r B.fail.reduced w Y (B.valid_first G r) sel h off g
  exact ⟨t,⟨v,(selected_agrees G r k sel x hx).trans B.first⟩,eq⟩

theorem heavy_locked (sp : IsSpanning G r p) (heavy : Heavy G r Y x) :
    Locked G r x f Y := by
  obtain ⟨h,late,rich⟩ := heavy
  have use := B.late_usable G r h late
  have hx : h ≠ x := by intro e0;subst h;exact late .refl
  obtain ⟨m,term⟩ := B.terminal_is_head G r
  have top := fun i => path_heads_above G r Y term.1 B.path i (sp i)
  have xh := (ancestors_compare G r Y (top x) (top h)).resolve_right late
  obtain ⟨l,w,sel,_⟩ := selected_root_path G r Y (B.valid_first G r) x.val
  have pin : ∀ X, Seam G r x e f X → Extends G r X l := by
    intro X s
    exact selected_by_agreement G r sel (fun i im =>
      B.triangle_agreement G r h hx rich use X s i
        (below_trans G r Y (path_heads_above G r Y w sel i im) xh))
  intro t v i ih
  exact selected_agrees G r (B.seam_prefix_forced G r l w pin t v.1 v.2) sel i
    (on_selected_walk G r Y i w sel ih)

omit [DecidableEq E] in
theorem cut_to_last (all : ∀ t ∈ Q, t x = f) (T W : Tree)
    (vt : Fibre G r x f T) (vw : Fibre G r x f W) (ne : W ≠ T) (ty : T ≠ Y)
    (sep : ¬RowBypass G r x f T Y W) : RowCut G r x f T Y q := by
  have m := B.contains G r W vw.1 vw.2
  have src : ∀ t ∈ Q, Fibre G r x f t := fun t h => ⟨((B.order.2.1 t).mp h).1,all _ h⟩
  have trip : Frontier.Trip (Exchange G r) Y q Q := ⟨B.start,B.finish,B.order.2.2⟩
  obtain ⟨pre,post,eq⟩ := split_point W Q m
  have nd := B.order.1
  rw [eq] at trip nd src
  have pc := Frontier.prefix_trip trip
  have tc := Frontier.suffix_trip trip
  have tp : T ∈ pre := by
    apply Classical.byContradiction
    intro n
    apply sep
    refine ⟨_,pc.start,pc.finish,pc.adj,?_⟩
    intro t h
    have mem : t ∈ pre ++ W::post := by rw [List.append_cons];exact List.mem_append_left _ h
    refine ⟨(src t mem).1,(src t mem).2,?_⟩
    intro e0
    subst t
    exact ne (List.mem_singleton.mp ((List.mem_append.mp h).resolve_left n)).symm
  have away : ∀ t ∈ W::post, t ≠ T :=
    fun t h => Ne.symm ((List.pairwise_append.mp nd).2.2 T tp t h)
  have ret : RowBypass G r x f T W q := by
    refine ⟨_,tc.start,tc.finish,tc.adj,?_⟩
    intro t h
    have v := src t (List.mem_append_right _ h)
    exact ⟨v.1,v.2,away t h⟩
  exact ⟨vt.1,vt.2,ty,away _ tc.last,fun h => sep (bypass_trans G r h (bypass_symm G r ret))⟩

theorem heavy_cut (sp : IsSpanning G r p) (heavy : Heavy G r Y x) :
    ∃ T, RowCut G r x f T Y q := by
  obtain ⟨S,run⟩ := first_run_exists G r x f Q
  obtain ⟨X,s⟩ := B.seam G r
  rcases run.rest with eq | ⟨D,a,eq,hd,d⟩
  · obtain ⟨h,late,rich⟩ := heavy
    have hx : h ≠ x := by intro e0;subst h;exact late .refl
    obtain ⟨T,W,vt,vw,wh,sy,sx⟩ := B.blocked_triangle G r h hx rich (B.late_usable G r h late) X s
    have wt : W ≠ T := fun e0 => wh (congrFun e0.symm h)
    have ty : T ≠ Y := by
      intro e0;subst T
      obtain ⟨m,term⟩ := B.terminal_is_head G r
      have xm : x ≠ m := by
        intro em;subst m
        exact late (path_heads_above G r Y term.1 B.path h (sp h))
      exact sx (terminal_bypass G r vs B.fail.nd B.fail.cover B.fail.reduced x f Y vt.1 vt.2
        m xm term B.path X W s.1 vw.1 s.2.1 vw.2 (B.seam_different G r X s) wt)
    exact ⟨T,B.cut_to_last G r (by rw [← eq];exact run.rows) T W vt vw wt ty sy⟩
  · obtain ⟨T,_,_,_,_,cut,_⟩ :=
      (B.multiple_cut G r X s S D a eq (B.seam_in_first_run G r S run X s) run.rows hd d).2
    exact ⟨T,cut⟩

end FailureSplit
end Knuth
#print axioms Knuth.FailureSplit.heavy_locked
#print axioms Knuth.FailureSplit.heavy_cut

