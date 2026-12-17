import CircleBridge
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


def relabel (i : tiny) : Head := if h : i.val = r then x else ⟨i.val,h⟩

theorem relabel_inj (i j : tiny) (eq : relabel r x i = relabel r x j) : i = j := by
  apply Subtype.ext
  by_cases hi : i.val = r <;> by_cases hj : j.val = r <;>
      simp only [relabel,hi,hj,dif_pos,dif_neg,Subtype.mk.injEq] at eq
  · exact hi.trans hj.symm
  · exact False.elim (j.property (congrArg Subtype.val eq.symm))
  · exact False.elim (i.property (congrArg Subtype.val eq))
  · have h := congrArg Subtype.val eq
    exact h

theorem relabel_sur (i : Head) : ∃ k, relabel r x k = i := by
  by_cases h : i = x
  · subst i
    exact ⟨ι,by simp [relabel]⟩
  · exact ⟨⟨i.val,fun e => h (Subtype.ext e)⟩,by simp [relabel,i.property]⟩

variable [DecidableEq E]

theorem lifted_even (b : small) (odd : Odd H x.val P b)
    (i : tiny) (nb : b i ≠ P i) (ir : i.val ≠ r)
    (X : Tree) (xx : X x = p x) (xj : X ⟨i.val,ir⟩ = p ⟨i.val,ir⟩)
    (same : ∀ k, k ≠ x → k ≠ ⟨i.val,ir⟩ → X k = up b k) :
    ∃ ys : List Head, ys.Nodup ∧ (∀ j, j ∈ ys) ∧
      ∃ k, ys.countP (diffMark G r p X) = k+k := by
  obtain ⟨xs,nd,cov,k,cnt⟩ := odd
  refine ⟨xs.map (relabel r x),nodup_map_mem _ _ nd (fun a _ b _ => relabel_inj r x a b),?_,k,?_⟩
  · intro j
    obtain ⟨a,h⟩ := relabel_sur r x j
    exact List.mem_map.mpr ⟨a,cov _,h⟩
  have less := difference_count_replace H x.val P b xs nd i (cov _) (Ne.symm nb)
  have id : (xs.map (relabel r x)).countP (diffMark G r p X) =
      xs.countP (diffMark H x.val (replace H x.val P i (b i)) b) := by
    rw [List.countP_map]
    apply List.countP_congr
    intro u _
    simp only [Function.comp_apply,diffMark]
    by_cases hit : u = i
    · subst u
      rw [show relabel r x i = ⟨i.val,ir⟩ from dif_neg ir,replace_at,xj]
      simp
    rw [replace_away _ _ _ _ _ _ hit]
    by_cases ur : u.val = r
    · have ub : b u = P u := Classical.byContradiction (fun ne => aux_gap_old G r p x b u ne ur)
      rw [show relabel r x u = x from dif_pos ur,xx,ub]
      simp
    · let j : Head := ⟨u.val,ur⟩
      have jx : j ≠ x := fun h => u.property (congrArg Subtype.val h)
      have ji : j ≠ ⟨i.val,ir⟩ := fun h => hit (Subtype.ext (by have e := congrArg Subtype.val h; exact e))
      have here := same j jx ji
      have eqv : p (relabel r x u) = X (relabel r x u) ↔ P u = b u := by
        rw [show relabel r x u = j from dif_neg ur,here]
        exact ⟨fun h => ((aux_match G r p x e b u ur).mpr h.symm).symm,
          fun h => ((aux_match G r p x e b u ur).mp h.symm).symm⟩
      simp only [ne_eq,eqv]
  rw [id]
  omega

theorem light_seam (rt : G.tail e.val = r)
    (hp : Valid G r p) (ring : Ring H x.val P) (goal : Goal H x.val P) :
    ∃ X, Seam G r x e (p x) X ∧ ∃ ys : List Head, ys.Nodup ∧ (∀ j, j ∈ ys) ∧
      ∃ k, ys.countP (diffMark G r p X) = k+k := by
  obtain ⟨b,gb,⟨i,en,agree⟩,odd⟩ := goal
  have hb := gray_valid H x.val gb
  have nb := entry_ne H x.val en
  have ir := aux_gap_old G r p x b i nb
  let j : Head := ⟨i.val,ir⟩
  have jx : j ≠ x := fun eq => i.property (congrArg Subtype.val eq)
  have off : ¬ Below H x.val P x.val r := fun h =>
    x.property (end_root G r p (old_root_ray G r p x hp h))
  have jr := through_gap H x.val ring i en.1 agree off
  have after := all_before_tail H x.val ring.inj i
    (through_gap H x.val ring i en.1 agree (tail_outside H x.val en.1))
    (joint_left H x.val jr)
  rw [aux_tail G r p x p i ir] at after
  have last := bridge_tail G r p x b ir (joint_right H x.val jr)
  have before := old_avoid G r p x e b (joint_right H x.val after)
  have first := old_before G r p x e b hb (valid_below H x.val b hb i.val) last
  have tail := old_before G r p x e b hb last .refl
  have nj := mt (aux_match G r p x e b i ir).mpr nb
  obtain ⟨X,hx,xx,mov,xj,same⟩ := repair G r (up b) (aux_valid G r p x e rt b hb) x j jx
    e (p x) (chosen_at_fromAux G r x e z₀ b) (p j) nj before first tail
  obtain ⟨l,nd,cov,adj,hd⟩ := gb
  obtain ⟨tl,rfl⟩ := List.head?_eq_some_iff.mp hd
  exact ⟨X,⟨hx,xx,b,tl,nd,cov,adj,mov⟩,lifted_even G r p x e b odd i nb ir X xx xj same⟩

end Knuth.Circle

