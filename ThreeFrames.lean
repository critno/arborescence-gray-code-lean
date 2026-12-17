import Layer
set_option autoImplicit false
namespace Knuth
variable {V E : Type} (G : Digraph V E) (r : V) [DecidableEq V] [DecidableEq E]
local notation "Tree" => ParentMap G r
local notation "Head" => {y : V // y ≠ r}


def spine (p : List E) : List Head := select (fun y => y ≠ r) (p.map G.head)

omit [DecidableEq E] in
@[simp] theorem spine_mem (h : Head) (p : List E) : h ∈ spine G r p ↔ h.val ∈ p.map G.head :=
  mem_select _ _ _

omit [DecidableEq E] in
theorem spine_sorted (a : Tree) (ha : Valid G r a) {s t : V} {p : List E}
    (w : Walk G s t p) (sel : Extends G r a p) :
    (spine G r p).Pairwise
      (fun i j => validDepth G r a ha i.val < validDepth G r a ha j.val) ∧
    ∀ x ∈ p.map G.head, validDepth G r a ha s < validDepth G r a ha x := by
  let dep := validDepth G r a ha
  induction w with
  | nil => exact ⟨by simp [spine,select],by simp⟩
  | @cons d z p w ih =>
    obtain ⟨h,rfl⟩ := sel d List.mem_cons_self
    obtain ⟨sorted,high⟩ := ih (fun e hm => sel e (List.mem_cons_of_mem _ hm))
    rw [(a h).property] at high
    have step := validDepth_pred G r a ha h
    have s0 : dep (G.tail (a h).val) < dep h.val := Nat.lt_of_succ_le (Nat.le_of_eq step)
    have eq : spine G r ((a h).val :: p) = h :: spine G r p := by
      simp [spine,select,(a h).property,h.property]
    refine ⟨?_,?_⟩
    · rw [eq]
      exact List.pairwise_cons.mpr ⟨fun j m => high j.val ((spine_mem G r j p).mp m),sorted⟩
    · intro v hv
      rw [List.map_cons,(a h).property] at hv
      rcases List.mem_cons.mp hv with he|hm
      · subst v; exact s0
      · exact Nat.lt_trans s0 (high v hm)

omit [DecidableEq V] [DecidableEq E] in
theorem sorted_inj {A : Type} {l : List A} {rank : A → Nat}
    (sorted : l.Pairwise (fun i j => rank i < rank j)) :
    ∀ a ∈ l, ∀ b ∈ l, rank a = rank b → a = b := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨lo,nd⟩ := List.pairwise_cons.mp sorted
    intro a ma b mb eq
    rcases List.mem_cons.mp ma with ha|ha <;> rcases List.mem_cons.mp mb with hb|hb
    · exact ha.trans hb.symm
    · subst a; have := lo b hb;omega
    · subst b; have := lo a ha;omega
    · exact ih nd a ha b hb eq

omit [DecidableEq E] in
theorem tail_on_spine {s : V} {p : List E} (w : Walk G r s p)
    (a : Tree) (sel : Extends G r a p) (i : Head) (hi : i ∈ spine G r p) :
    G.tail (a i).val ∈ r :: p.map G.head := by
  obtain ⟨d,dm,eq⟩ := List.mem_map.mp ((spine_mem G r i p).mp hi)
  rw [chosen_identify G r a i (sel d dm) eq,← walk_vertices G w]
  exact List.mem_append_left _ (List.mem_map.mpr ⟨d,dm,rfl⟩)

/-- The collapsed level of an off-spine vertex is the position of its
    eventual attachment, not necessarily the depth of its immediate parent. -/
def profile (p : List E) (dep : V → Nat) (a : Head) (s t : Nat) (v : V) : Nat :=
  if v ∈ r :: p.map G.head then dep v else if v = a.val then s else t

omit [DecidableEq E] in
theorem profile_on {p : List E} (dep : V → Nat) (a : Head) (s t : Nat) {v : V}
    (m : v ∈ r :: p.map G.head) : profile G r p dep a s t v = dep v := by
  simp only [profile,if_pos m]

omit [DecidableEq E] in
theorem profile_left {p : List E} (dep : V → Nat) (a : Head) (s t : Nat)
    (off : a.val ∉ p.map G.head) : profile G r p dep a s t a.val = s := by
  simp [profile,off,a.property]

omit [DecidableEq E] in
theorem profile_right {p : List E} (dep : V → Nat) (a b : Head) (s t : Nat)
    (off : b.val ∉ p.map G.head) (ab : a ≠ b) : profile G r p dep a s t b.val = t := by
  have ba : b.val ≠ a.val := fun e => ab (Subtype.ext e.symm)
  simp [profile,off,b.property,ba]

variable {vs : List V} {n : Nat} {p : List E} {x : {y : V // y ≠ r}}
variable {e f : {d : E // G.head d = x.val}} {Y X q : ParentMap G r}
namespace ThreeRows
variable (B : ThreeRows G r vs n p x e f Y X q)
include B

omit [DecidableEq E] in
theorem no_shortcut (U : Tree) (uf : U x = f) (level : V → Nat)
    (L : Layer G r U (spine G r p) level) :
    NoShortcut G r U (spine G r p) level := by
  intro i m d nd nr
  have ix : i ≠ x := by
    intro eq
    subst i
    rcases B.binary d with e0|e0
    · exact nr (e0 ▸ B.split.root)
    · exact nd (e0.trans uf.symm)
  apply Nat.le_of_not_lt
  intro low
  have valid := valid_replace_of_avoid G r U i d L.valid (L.low_avoid (i := i) low)
  have frozen := (replace_away G r U i d x (Ne.symm ix)).trans uf
  have eq := selected_agrees G r (B.fixed _ valid frozen) (B.fixed _ L.valid uf)
    i ((spine_mem G r i p).mp m)
  exact nd ((replace_at G r U i d).symm.trans eq)

omit [DecidableEq E] in
theorem frame (U : Tree) (hu : Valid G r U) (uf : U x = f) (level : V → Nat)
    (sp : ∀ v ∈ r :: p.map G.head, level v = validDepth G r X B.cut.1 v)
    (off : ∀ i : Head, i.val ∉ p.map G.head → level (G.tail (U i).val) = level i.val) :
    Layer G r U (spine G r p) level := by
  have sel := B.fixed _ B.cut.1 B.cut.2.1
  let dep := validDepth G r X B.cut.1
  have srt := (spine_sorted G r X B.cut.1 B.term.1 sel).1
  have eq : ∀ i ∈ spine G r p, level i.val = dep i.val :=
    fun i hi => sp i.val (List.mem_cons_of_mem _ ((spine_mem G r i p).mp hi))
  refine ⟨hu,?_,?_,?_,?_⟩
  · rw [sp r List.mem_cons_self]
    exact depth_unique G r X (validDepth_depth G r X B.cut.1 r) .root
  · intro i hi j hj same
    exact sorted_inj (rank := fun i : Head => dep i.val) srt i hi j hj
      ((eq i hi).symm.trans (same.trans (eq j hj)))
  · intro i hi
    have e0 := selected_agrees G r (B.fixed _ hu uf) sel i ((spine_mem G r i p).mp hi)
    rw [e0,eq i hi,sp _ (tail_on_spine G r B.term.1 X sel i hi)]
    exact validDepth_pred G r X B.cut.1 i
  · intro i no
    exact off i (fun h => no ((spine_mem G r i p).mpr h))

theorem all_frames {a b : Head} (T : TwoOutside G r p Y X q a b) :
    let dep := validDepth G r X B.cut.1
    let s := dep (G.tail (X a).val)
    let t := dep (G.tail (X b).val)
    Layer G r q (spine G r p) (profile G r p dep a s s) ∧
    Layer G r X (spine G r p) (profile G r p dep a s t) ∧
    Layer G r Y (spine G r p) (profile G r p dep a t t) := by
  let dep := validDepth G r X B.cut.1
  let s := dep (G.tail (X a).val)
  let t := dep (G.tail (X b).val)
  have aa := (T.off a).mpr (Or.inl rfl)
  have bb := (T.off b).mpr (Or.inr rfl)
  have da := (B.outer_defaults G r T).1.1
  have db := (B.outer_defaults G r T).2.1
  have src := B.outer_sources G r T
  have on' := fun l h v m => profile_on G r (p := p) dep a l h (v := v) m
  have outa := fun l h => profile_left G r (p := p) dep a l h aa
  have outb := fun l h => profile_right G r (p := p) dep a b l h bb T.ab
  refine ⟨B.frame G r q (B.split.valid_last G r) B.split.last _ (on' s s) ?_,
    B.frame G r X B.cut.1 B.cut.2.1 _ (on' s t) ?_,
    B.frame G r Y (B.split.valid_first G r) B.split.first _ (on' t t) ?_⟩
  · intro i off
    rcases (T.off i).mp off with e0|e0
    · subst i; rw [← T.right.same a T.ab,on' s s _ da,outa s s]
    · subst i; rw [src.2,outa s s,outb s s]
  · intro i off
    rcases (T.off i).mp off with e0|e0
    · subst i; rw [on' s t _ da,outa s t]
    · subst i; rw [on' s t _ db,outb s t]
  · intro i off
    rcases (T.off i).mp off with e0|e0
    · subst i; rw [src.1,outb t t,outa t t]
    · subst i; rw [← T.left.same b (Ne.symm T.ab),on' t t _ db,outb t t]

end ThreeRows
end Knuth
#print axioms Knuth.ThreeRows.no_shortcut
#print axioms Knuth.ThreeRows.all_frames

