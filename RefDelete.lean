import RefFuel

set_option autoImplicit false
namespace Knuth.Reference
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
theorem delete_below (a : small) {s y : V} (h : Below D r a s y) :
    Below G r (up a) s y := by
  induction h with
  | refl => exact .refl
  | step i _ ih => exact .step i ih

omit [DecidableEq V] in
theorem delete_joint (b : small) {s y : V} (h : Joint D r P b s y) :
    Joint G r p (up b) s y := by
  induction h with
  | refl => exact .refl
  | step i eq _ ih =>
    exact .step i (Subtype.ext (congrArg (fun d => d.val.val) eq)) ih

omit [DecidableEq V] in
theorem delete_faithful (b : small) (fb : Faithful D r P b) : Faithful G r p (up b) := by
  intro i n
  have miss : b i ≠ P i := fun eq => n (Subtype.ext (congrArg (fun d => d.val.val) eq))
  exact delete_joint G r p x e ne b (fb _ miss)

theorem delete_marked (rt : G.tail e.val = r) (b : small) (hb : Valid D r b)
    (s : V) (mark : Below G r p r s) (mb : Marked D r P b s) :
    Marked G r p (up b) s := by
  by_cases sr : s = r
  · subst s
    exact suffix_trivial G r ((valid_forget_delete_iff G r _ _).mpr hb)
  intro y h
  have smallh : Lane D r P s y := by
    induction h with
    | start => exact .start
    | add d legal h ih =>
      have nd : d ≠ e.val := by
        intro eq
        subst d
        rw [rt] at h
        exact sr (lane_legal G r h mark).symm
      refine Lane.add (G := D) ⟨d,nd⟩ ?_ ih
      intro low
      exact legal (delete_below G r x e P low)
  exact delete_below G r x e b (mb y smallh)

omit [DecidableEq V] in
theorem delete_binary (two : Binary G r p) : Binary D r P := by
  intro i a b ha hb
  let f : {d : {d : E // d ≠ e.val} // (D).head d = i.val} →
      {d : E // G.head d = i.val} := fun d => ⟨d.val.val,d.property⟩
  have eq := two i (f a) (f b)
    (fun h => ha (Subtype.ext (Subtype.ext (by have q := congrArg Subtype.val h; exact q))))
    (fun h => hb (Subtype.ext (Subtype.ext (by have q := congrArg Subtype.val h; exact q))))
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun d : {u : E // G.head u = i.val} => d.val) eq

theorem delete_budget (two : Binary G r p) {xs : List V} (bd : Budget G r p xs) :
    Budget D r P (xs.erase x.val) := by
  intro i a n
  let old : {d : E // G.head d = i.val} := ⟨a.val.val,a.property⟩
  have miss : old ≠ p i := fun eq =>
    n (Subtype.ext (Subtype.ext (by have q := congrArg Subtype.val eq; exact q)))
  have diff : i.val ≠ x.val := by
    intro eq
    have same : i = x := Subtype.ext eq
    subst i
    have alt := two x old e miss ne
    have vals := congrArg Subtype.val alt
    exact a.val.property vals
  exact (List.mem_erase_of_ne diff).mpr (bd _ old miss)

theorem deletion_order_lift (b : small) (gb : GrayFrom D r b) :
    ∃ tail : List Tree, DeletionOrder G r x e (up b :: tail) := by
  obtain ⟨l,nd,cov,adj,hd⟩ := gb
  obtain ⟨tl,rfl⟩ := List.head?_eq_some_iff.mp hd
  refine ⟨tl.map up,nodup_map_mem (b::tl) up nd (fun _ _ _ _ => forgetDelete_inj G r e.val),
    ?_,adjacent_map up (fun a b => (exchange_forget_delete_iff G r _ a b).mpr) _ adj⟩
  intro a
  change a ∈ (b::tl).map up ↔ _
  constructor
  · intro ha
    obtain ⟨a',ha',rfl⟩ := List.mem_map.mp ha
    exact ⟨(valid_forget_delete_iff G r _ _).mpr ((cov _).mp ha'),
      (avoids_arc_iff_at_head G r x e _).mp (forget_avoids G r _ _)⟩
  · rintro ⟨ha,hn⟩
    let q := restrictDelete G r e.val a ((avoids_arc_iff_at_head G r x e a).mpr hn)
    have eq : up q = a := forget_restrict G r _ _ _
    exact List.mem_map.mpr ⟨q,(cov _).mpr ((valid_forget_delete_iff G r _ q).mp (eq ▸ ha)),eq⟩

include ne in
theorem base_order [DecidableEq E] (rt : G.tail e.val = r) (inj : Injective G r p)
    (two : Binary G r p) (vs xs : List V) (nd : vs.Nodup) (cov : ∀ y, y ∈ vs)
    (bd : Budget G r p xs) (ih : Smaller (vs.length + xs.length))
    (row : ∃ t : Tree, Valid G r t ∧ t x ≠ e) (s : V) (mark : Below G r p r s) :
    ∃ Y : Tree, ∃ tail, DeletionOrder G r x e (Y::tail) ∧
      Faithful G r p Y ∧ Marked G r p Y s := by
  have mem := bd x e ne
  have mpos := List.length_pos_of_mem mem
  have solver : Solve D r P := ih _ _ D r vs (xs.erase x.val) P nd cov
    (delete_budget G r p x e ne two bd) (fun i j => inj i j) (delete_binary G r p x e ne two)
    (by rw [List.length_erase_of_mem mem]; omega)
  obtain ⟨t,ht,nt⟩ := row
  let a := restrictDelete G r e.val t ((avoids_arc_iff_at_head G r x e t).mpr nt)
  have h : Valid D r a := (valid_forget_delete_iff G r _ a).mp ht
  have mark' : Below D r P r s := by
    induction mark with
    | refl => exact .refl
    | step i _ ih => exact .step i ih
  obtain ⟨b,gb,fb,mb⟩ := solver ⟨a,h⟩ s mark'
  obtain ⟨tl,ord⟩ := deletion_order_lift G r x e b gb
  exact ⟨_,tl,ord,delete_faithful G r p x e ne b fb,
    delete_marked G r p x e ne rt b (gray_valid D r gb) s mark mb⟩
end Knuth.Reference
#print axioms Knuth.Reference.base_order

