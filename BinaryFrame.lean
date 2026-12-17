import UpperPrefix
set_option autoImplicit false
namespace Knuth
variable {V E : Type} (G : Digraph V E) (r : V) [DecidableEq V] [DecidableEq E]
local notation "Tree" => ParentMap G r
local notation "Head" => {y : V // y ≠ r}



theorem carry_to_last {A : Type} {L : List A} (F : A → Prop)
    (mono : L.Pairwise (fun u v => F u → F v)) {u a : A}
    (mu : u ∈ L) (last : L.getLast? = some a) (fu : F u) : F a := by
  obtain ⟨P,rfl⟩ := List.getLast?_eq_some_iff.mp last
  rcases List.mem_append.mp mu with m|m
  · exact (List.pairwise_append.mp mono).2.2 u m a (by simp) fu
  · exact List.mem_singleton.mp m ▸ fu

variable {vs : List V} {n : Nat} {p : List E} {x : {y : V // y ≠ r}}
variable {e f : {d : E // G.head d = x.val}} {Q : List (ParentMap G r)} {Y q T : ParentMap G r}
variable {b : {y : V // y ≠ r}}
namespace CutFrame
variable (C : CutFrame G r vs n p x e f Q Y q T b)
include C
local notation "d" => C.rank G r
local notation "dT" => validDepth G r T (And.left (C.vt G r))


theorem deletion_order {s : Nat} (an : C.Anchor G r s) {L : List Tree}
    (h : (C.ubook G r s).Order (C.extended G r s) L) :
    ∃ P, DeletionOrder G r x e (P ++ L) ∧ (P ++ L).head? = some Y := by
  obtain ⟨P,hp,nd,adj,mem⟩ := C.upper_prefix G r an
  have right := fun u => (h.mem u).trans (C.u_legal G r an (Nat.le_refl _) u)
  refine ⟨P,⟨List.pairwise_append.mpr ⟨nd,h.nd,?_⟩,?_,attach_chain adj h.hd h.adj⟩,
    by rw [List.head?_append,hp];rfl⟩
  · intro i mi j mj eq
    subst j
    obtain ⟨_,ib,ne⟩ := (mem i).mp mi
    exact ne (C.exclusive G r ib ((right i).mp mj).1)
  intro u
  rw [List.mem_append,mem,right]
  constructor
  · rintro (⟨⟨v,uf⟩,_⟩|⟨_,v,ne⟩)
    · exact ⟨v,fun h0 => C.split.neq G r (uf.symm.trans h0)⟩
    · exact ⟨v,ne⟩
  · rintro ⟨v,ne⟩
    by_cases eq : u = T
    · subst u;exact Or.inr ⟨fun i h0 => False.elim (h0 rfl),v,ne⟩
    rcases C.deletion_arms G r an v ne with ⟨f0,up⟩|low
    · exact Or.inl ⟨f0,up,eq⟩
    · exact Or.inr ⟨low,v,ne⟩

/-- No third label at x. The monotonicity of the chain order transports
    a hypothetical low change to the final row, where all such changes are
    forbidden. There is no need to choose labels at all coordinates at once. -/
theorem binary (g : {g : E // G.head g = x.val}) : g = e ∨ g = f := by
  by_cases ge : g = e
  · exact Or.inl ge
  right
  apply Classical.byContradiction
  intro gf
  obtain ⟨s,an⟩ := C.anchor G r
  obtain ⟨L,h⟩ := C.u_order G r s
  obtain ⟨P,ord,start⟩ := C.deletion_order G r an h
  obtain ⟨u,vu,hg⟩ := reduced_parent G r C.split.fail.reduced x g
  have ne : u x ≠ e := fun eq => ge (hg.symm.trans eq)
  have nf : u x ≠ f := fun eq => gf (hg.symm.trans eq)
  have m : u ∈ L := by
    rw [h.mem,C.u_legal G r an (Nat.le_refl _)]
    exact ⟨(C.deletion_arms G r an vu ne).resolve_left (fun w => nf w.1.2),vu,ne⟩
  have last := List.getLast?_eq_getLast (List.ne_nil_of_mem m)
  let a := L.getLast (List.ne_nil_of_mem m)
  have end_f : a x = f := C.split.endpoint_fixed G r (P ++ L) a ord start
    (by rw [List.getLast?_append,last];rfl)
  obtain ⟨onsp,v,_⟩ := (C.u_legal G r an (Nat.le_refl _) a).mp
    ((h.mem a).mp (List.mem_of_getLast? last))
  have act : (C.ubook G r s).Active a (d x.val - s) := by
    refine carry_to_last (fun v => (C.ubook G r s).Active v (d x.val - s))
      (h.mono.imp fun w => w _) m last ⟨x,?_,?_⟩
    · simp only [ubook,Layer.restricted,ulevel,if_pos (C.xb G r),Nat.le_refl]
    · exact fun eq => nf (eq.trans (C.vt G r).2)
  obtain ⟨i,lo,change⟩ := act
  have ib := ((C.mem_extended G r _ _).mp (onsp i change)).2
  simp only [ubook,Layer.restricted,ulevel,if_pos ib] at lo
  have ix : d i.val ≤ d x.val := by have := an.le;omega
  exact change ((C.fixed G r ⟨v,end_f⟩ ix).trans (C.fixed G r (C.vt G r) ix).symm)

end CutFrame
end Knuth
#print axioms Knuth.CutFrame.binary

