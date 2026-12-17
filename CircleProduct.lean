import CircleMask
set_option autoImplicit false
namespace Knuth.Circle
open Reference
variable {V E : Type} (G : Digraph V E) (r : V)
local notation "Head" => {y : V // y ≠ r}
local notation "Tree" => ParentMap G r

variable (s : {y : V // y ≠ r} → Prop)

variable (a : ParentMap G r)
local notation "join" => (fun v : Tree × Tree => mix G r s (Prod.fst v) (Prod.snd v))
def Canon (v : Tree × Tree) : Prop :=
  (∀ i, ¬s i → v.1 i = a i) ∧ (∀ i, s i → v.2 i = a i)

theorem join_inj {v w : Tree × Tree} (cv : Canon G r s a v) (cw : Canon G r s a w)
    (eq : join v = join w) : v = w := by
  apply Prod.ext
  · funext i
    by_cases h : s i
    · exact (inside G r s v.1 v.2 i h).symm.trans
        ((congrFun eq i).trans (inside G r s w.1 w.2 i h))
    · exact (cv.1 i h).trans (cw.1 i h).symm
  · funext i
    by_cases h : s i
    · exact (cv.2 i h).trans (cw.2 i h).symm
    · exact (outside G r s v.1 v.2 i h).symm.trans
        ((congrFun eq i).trans (outside G r s w.1 w.2 i h))

theorem join_flip {v w : Tree × Tree} (cv : Canon G r s a v) (cw : Canon G r s a w)
    (move : ProductMove (Exchange G r) (Exchange G r) v w) :
    Exchange G r (join v) (join w) := by
  rcases move with ⟨⟨i,diff,same⟩,eq⟩|⟨eq,i,diff,same⟩
  · have yes : s i := Classical.byContradiction (fun h =>
      diff (congrArg Subtype.val ((cv.1 i h).trans (cw.1 i h).symm)))
    refine ⟨i,?_,?_⟩
    · simpa only [inside _ _ _ _ _ _ yes] using diff
    · intro k ne
      by_cases h : s k
      · simpa only [inside _ _ _ _ _ _ h] using (same k ne)
      · simp only [outside _ _ _ _ _ _ h,eq]
  · have no : ¬s i := fun h => diff (congrArg Subtype.val ((cv.2 i h).trans (cw.2 i h).symm))
    refine ⟨i,?_,?_⟩
    · simpa only [outside _ _ _ _ _ _ no] using diff
    · intro k ne
      by_cases h : s k
      · simp only [inside _ _ _ _ _ _ h,eq]
      · simpa only [outside _ _ _ _ _ _ h] using (same k ne)

variable [DecidableEq V]
theorem product (j : Head) (one : Closed G r s j) (va : Valid G r a)
    (A B : Tree) (l t : List Tree) (L : Slice G r a (fun i => ¬s i) A l) (T : Slice G r a s B t) :
    GrayFrom G r (mix G r s A B) := by
  let S := snake (A::l) (B::t)
  have canon : ∀ v ∈ S, Canon G r s a v := by
    intro v m
    obtain ⟨left,right⟩ := (mem_snake _ _ _).mp m
    exact ⟨((L.2.1 _).mp left).2,((T.2.1 _).mp right).2⟩
  refine ⟨S.map join,nodup_map_mem _ _ (nodup_snake _ _ L.1 T.1)
    (fun _ h _ k => join_inj G r s a (canon _ h) (canon _ k)),?_,?_,?_⟩
  · intro z
    constructor
    · intro m
      obtain ⟨v,h,rfl⟩ := List.mem_map.mp m
      obtain ⟨left,right⟩ := (mem_snake _ _ _).mp h
      exact mix_valid G r s j one _ _ ((L.2.1 _).mp left).1 ((T.2.1 _).mp right).1
    · intro vz
      let b := mix G r s z a
      let c := mix G r s a z
      have hl : b ∈ A::l := (L.2.1 _).mpr
        ⟨mix_valid G r s j one _ _ vz va,fun i => outside G r s z a i⟩
      have ht : c ∈ B::t := (T.2.1 _).mpr
        ⟨mix_valid G r s j one _ _ va vz,fun i => inside G r s a z i⟩
      refine List.mem_map.mpr ⟨(b,c),(mem_snake _ _ _).mpr ⟨hl,ht⟩,?_⟩
      change mix G r s b c = z
      funext i
      by_cases h : s i
      · exact (inside G r s b c i h).trans (inside G r s z a i h)
      · exact (outside G r s b c i h).trans (outside G r s a z i h)
  · exact adjacent_map_mem join S
      (adjacent_snake (fun _ _ => exchange_symm G r) _ _ L.2.2 T.2.2)
      (fun _ h _ k => join_flip G r s a (canon _ h) (canon _ k))
  · rw [List.head?_map,show S.head? = some (A,B) from snake_head _ _ _ _]
    rfl

end Knuth.Circle
#print axioms Knuth.Circle.product

