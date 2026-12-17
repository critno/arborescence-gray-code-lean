import CircleTools

set_option autoImplicit false
namespace Knuth.Circle
open Reference
variable {V E : Type} (G : Digraph V E) (r : V) [DecidableEq V]
local notation "Head" => {y : V // y ≠ r}
local notation "Tree" => ParentMap G r
variable (p : ParentMap G r) (x : {y : V // y ≠ r}) (e : {d : E // G.head d = x.val})
  (ne : e ≠ p x)

local notation "D" => deleteArcGraph G e.val
local notation "small" => ParentMap D r
local notation "P" => restrictDelete G r e.val p (Iff.mpr (avoids_arc_iff_at_head G r x e p) (Ne.symm ne))
local notation "up" => forgetDelete G r e.val


omit [DecidableEq V] in
theorem down_iff {u y : V} : Below D r P u y ↔ Below G r p u y := by
  constructor
  · exact delete_below G r x e P
  · intro h
    induction h with
    | refl => exact .refl
    | step i _ ih => exact .step i ih

omit [DecidableEq V] in
theorem down_ring (ring : Ring G r p) : Ring D r P := by
  have eq := fun a b => @down_iff V E G r p x e ne a b
  refine ⟨fun i j => ring.inj i j,?_,?_,?_⟩
  · obtain ⟨y,ny⟩ := ring.some
    exact ⟨y,mt (eq r y).mp ny⟩
  · exact fun y z ny nz => (eq y z).mpr (ring.all y z (mt (eq r y).mpr ny) (mt (eq r z).mpr nz))
  · intro i h a b ha hb
    let f : {d : {d : E // d ≠ e.val} // (D).head d = i.val} →
        {d : E // G.head d = i.val} := fun d => ⟨d.val.val,d.property⟩
    have same := ring.path i ((eq r i.val).mp h) (f a) (f b)
      (fun h => ha (Subtype.ext (Subtype.ext (by have q := congrArg Subtype.val h; exact q))))
      (fun h => hb (Subtype.ext (Subtype.ext (by have q := congrArg Subtype.val h; exact q))))
    exact Subtype.ext (Subtype.ext (by have q := congrArg Subtype.val same; exact q))

omit [DecidableEq V] in
theorem up_gap (b : small) (g : Gap D r P b) : Gap G r p (up b) := by
  obtain ⟨i,hi,rest⟩ := g
  have eq := fun a b => @down_iff V E G r p x e ne a b
  refine ⟨i,⟨mt (eq _ _).mpr hi.1,delete_below G r x e P hi.2⟩,?_⟩
  intro j nj ji
  exact Subtype.ext (congrArg (fun d => d.val.val) (rest _ (mt (eq _ _).mp nj) ji))

variable [DecidableEq E]
omit [DecidableEq V] in
theorem up_odd (b : small) (h : Odd D r P b) : Odd G r p (up b) := by
  obtain ⟨xs,nd,cov,k,cnt⟩ := h
  refine ⟨xs,nd,cov,k,?_⟩
  rw [← cnt]
  apply List.countP_congr
  intro i _
  have eq : p i = up b i ↔ P i = b i := by
    constructor
    · intro h
      have q := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext q)
    · intro h
      exact Subtype.ext (congrArg (fun d => d.val.val) h)
  simp only [diffMark,ne_eq,eq]

include ne in
theorem get_order {vs : List V} {n : Nat} (C : Minor G r vs n)
    (ring : Ring G r p) (rt : G.tail e.val = r) (ih : Before (vs.length+n))
    (row : ∃ a : Tree, Valid G r a ∧ a x ≠ e) :
    ∃ Y : Tree, ∃ tail, DeletionOrder G r x e (Y::tail) ∧ Gap G r p Y ∧ Odd G r p Y := by
  obtain ⟨a,ha,na⟩ := row
  have pos := tree_bound_pos G r C.bd a ha
  have drop : TreeBound D r (n-1) :=
    tree_bound_drop G r D r C.bd up (fun _ _ _ _ => forgetDelete_inj G r e.val)
      (fun b => (valid_forget_delete_iff G r _ b).mpr)
      _ (valid_replace_root G r a x e rt ha) (by
        intro b _ eq
        have q := (congrFun eq x).trans (replace_at _ _ _ _ _)
        exact forget_avoids G r _ b x (congrArg Subtype.val q))
  have prev : SmallerA (vs.length+(n-1)+1) := by
    intro U F inst₁ inst₂ G' s ys m nd cov bd h
    exact C.ih _ _ G' s ys m nd cov bd (by omega)
  let t := restrictDelete G r e.val a ((avoids_arc_iff_at_head G r x e a).mpr na)
  have C' : Minor D r vs (n-1) := ⟨C.nd,C.cov,drop,prev,t,(valid_forget_delete_iff G r _ t).mp ha⟩
  obtain ⟨b,gb,gap,odd⟩ := ih _ _ _ _ _ _ _ C' (down_ring G r p x e ne ring) (by omega)
  obtain ⟨tail,ord⟩ := deletion_order_lift G r x e b gb
  exact ⟨_,tail,ord,up_gap G r p x e ne b gap,up_odd G r p x e ne b odd⟩
end Knuth.Circle
#print axioms Knuth.Circle.get_order

