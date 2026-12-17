import CircleHit
import CircleContract
set_option autoImplicit false
namespace Knuth.Circle
open Reference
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
local notation "ι" => (Subtype.mk r (Ne.symm (Subtype.property x)) : {y : V // y ≠ x.val})


variable {vs : List V} {n : Nat} [DecidableEq E]

theorem keep_gap_switch (Y : Tree) (gap : Gap G r p Y)
    (off : ¬ Below G r p r x.val) (nx : Y x ≠ p x)
    (rt : G.tail e.val = r) (odd : Odd G r p Y) :
    Gap G r p (replace G r Y x e) ∧ Odd G r p (replace G r Y x e) := by
  obtain ⟨i,_,all⟩ := gap
  have ix : x=i := Classical.byContradiction (fun h => nx (all x off h))
  subst i
  refine ⟨⟨x,⟨off,by rw [replace_at,rt]; exact .refl⟩,fun j h ji =>
    (replace_away G r Y x e j ji).trans (all j h ji)⟩,?_⟩
  obtain ⟨xs,nd,cov,k,cnt⟩ := odd
  refine ⟨xs,nd,cov,k,?_⟩
  rw [← cnt]
  apply List.countP_congr
  intro j _
  by_cases jx : j=x
  · subst j
    have ne : e ≠ p x := entry_ne G r (show Entry G r p x e from ⟨off,by rw [rt]; exact .refl⟩)
    simp [diffMark,Ne.symm ne,Ne.symm nx]
  · simp only [diffMark,replace_away _ _ _ _ _ _ jx]

theorem enter_cycle (C : Minor G r vs n) (ring : Ring G r p)
    (rt : G.tail e.val = r) (off : ¬ Below G r p r x.val)
    (ih : Before (vs.length+n)) : Goal G r p := by
  have ne : e ≠ p x := entry_ne G r (show Entry G r p x e from ⟨off,by rw [rt]; exact .refl⟩)
  by_cases row : ∃ t : Tree, Valid G r t ∧ t x ≠ e
  case neg =>
    have ga := default_aux G r p x e C ring rt off
    have gr := no_rows_gray G r p x e rt ne row P ga
    refine optimal_goal G r C _ gr x ⟨off,?_⟩ ?_
    · rw [chosen_at_fromAux,rt]; exact .refl
    · intro i ix
      let k : tiny := ⟨i.val,fun h => ix (Subtype.ext h)⟩
      exact (aux_match G r p x e P k i.property).mp rfl
  obtain ⟨Y,tl,base,gap,odd⟩ := get_order G r p x e ne C ring rt ih row
  let q := (Y::tl).getLast (by simp)
  have t : (Y::tl).getLast? = some q := List.getLast?_eq_getLast (by simp)
  obtain ⟨vq,nq⟩ := (base.2.1 q).mp (List.mem_of_getLast? t)
  by_cases good : Y x = q x ∧ Y x = p x
  · have qf := good.1.symm.trans good.2
    obtain ⟨j,ent,all⟩ := gap
    have jx : j ≠ x := by rintro rfl; exact entry_ne G r ent good.2
    have seam := default_seam G r p x e C ring rt off j jx (Y j) ent
    refine ⟨Y,?_,⟨j,ent,all⟩,odd⟩
    obtain ⟨xs,nd,cov,k,cnt⟩ := odd
    have count := difference_count_replace G r p Y xs nd j (cov _) (Ne.symm (entry_ne G r ent))
    have even : ∃ k, xs.countP (diffMark G r Y (replace G r p j (Y j))) = k+k :=
      ⟨k,by rw [count_symm];omega⟩
    have front := even_general G r vs C.nd C.cov x e (p x) (Ne.symm ne)
      _ base Y _ q rfl t good.2 qf seam.1 seam.2.1 xs nd cov even
    exact complete_front G r x e (p x) rt (Ne.symm ne) _ base false Y _ seam front
  by_cases live : ∃ b, Valid (auxGraph G r (G.tail (q x).val)) x.val b
  · obtain ⟨X,seam⟩ := seam_exists G r x e (q x) rt (C.aux G r x e rt _) live q vq rfl
    obtain ⟨b,front,fy,_⟩ := free_start_front G r vs C.nd C.cov x e (q x) nq
      _ base Y q X rfl t rfl seam.1 seam.2.1
    have gr := complete_front G r x e (q x) rt nq _ base b Y X seam front
    cases b with
    | false => exact ⟨Y,gr,gap,odd⟩
    | true => exact ⟨_,gr,keep_gap_switch G r p x e Y gap off
        (fun h => good ⟨fy rfl,h⟩) rt odd⟩
  · exact ⟨Y,no_aux_gray G r x (q x) e nq rt Y tl base.1 base.2.1 base.2.2
      (noAux_condition_of_empty G r x e (q x) rt live),gap,odd⟩

end Knuth.Circle
#print axioms Knuth.Circle.enter_cycle

