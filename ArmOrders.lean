import SecondArm
set_option autoImplicit false
namespace Knuth
variable {V E : Type} (G : Digraph V E) (r : V) [DecidableEq V] [DecidableEq E]
local notation "Tree" => ParentMap G r
local notation "Head" => {y : V // y ≠ r}


structure FibreOrder (x : Head) (f : {g : E // G.head g = x.val}) (L : List Tree) : Prop where
  nd : L.Nodup
  adj : Adjacent (Exchange G r) L
  mem : ∀ u, u ∈ L ↔ Fibre G r x f u

variable {vs : List V} {n : Nat} {p : List E} {x : {y : V // y ≠ r}}
variable {e f : {d : E // G.head d = x.val}} {Q : List (ParentMap G r)} {Y q T : ParentMap G r}
variable {b : {y : V // y ≠ r}}
namespace CutFrame
variable (C : CutFrame G r vs n p x e f Q Y q T b)
include C
local notation "d" => C.rank G r
local notation "dT" => validDepth G r T (And.left (C.vt G r))


theorem u_frontier {u : Tree} (lo : C.Lower G r u) {v : V} (iv : C.InU G r v) :
    Changed G r T u v ↔ (C.ubook G r (d x.val)).Active u (d v - d x.val) := by
  constructor
  · rintro ⟨i,ne,bl⟩
    have iu := lo i (Ne.symm ne)
    have le := (C.below_before G r iv.2).mp bl
    refine ⟨i,?_,ne⟩
    simp only [ubook,Layer.restricted,ulevel,if_pos iu.2];omega
  · rintro ⟨i,le,ne⟩
    have iu := lo i (Ne.symm ne)
    simp only [ubook,Layer.restricted,ulevel,if_pos iu.2] at le
    have := iv.1
    exact ⟨i,ne,(C.below_before G r iv.2).mpr (by omega)⟩

theorem b_frontier {s : Nat} (an : C.Anchor G r s) {u : Tree}
    (up : C.Upper G r u) {v : V} (bv : C.InB G r v) :
    Changed G r T u v ↔ (C.bbook G r s).Active u (dT v - s) := by
  have vr : v ≠ r := by
    intro e0;subst v;exact Nat.not_le_of_gt (C.positive G r b) (by rw [← C.root G r];exact bv)
  constructor
  · rintro ⟨i,ne,bl⟩
    have ib := up i (Ne.symm ne)
    have le := (descendant_depth_eq G r T (C.vt G r).1 bl).1
    refine ⟨i,?_,ne⟩
    simp only [bbook,Layer.restricted,blevel,if_pos (show d b.val ≤ d i.val from ib)];omega
  · rintro ⟨i,le,ne⟩
    have ib := up i (Ne.symm ne)
    simp only [bbook,Layer.restricted,blevel,if_pos (show d b.val ≤ d i.val from ib)] at le
    have := C.b_positive G r an bv
    refine ⟨i,ne,(C.b_ord G r (j := ⟨v,vr⟩) ib bv).mpr ?_⟩
    change dT i.val ≤ dT v
    omega

theorem from_bottom {u v : Tree} (lo : C.Lower G r u) (lv : C.Lower G r v)
    (mo : ∀ h, (C.ubook G r (d x.val)).Active u h → (C.ubook G r (d x.val)).Active v h)
    (w : V) (hot : C.Hot G r v w) : C.Hot G r u w := by
  rcases hot with ⟨iw,n⟩|⟨bw,ch⟩
  · exact Or.inl ⟨iw,fun ch => n ((C.u_frontier G r lv iw).mpr
      (mo _ ((C.u_frontier G r lo iw).mp ch)))⟩
  · exact False.elim (C.no_b G r lv bw ch)

theorem towards_top {s : Nat} (an : C.Anchor G r s) {u v : Tree}
    (up : C.Upper G r u) (uv : C.Upper G r v)
    (mo : ∀ h, (C.bbook G r s).Active u h → (C.bbook G r s).Active v h)
    (w : V) (hot : C.Hot G r u w) : C.Hot G r v w := by
  rcases hot with ⟨iw,_⟩|⟨bw,ch⟩
  · exact Or.inl ⟨iw,C.no_u G r uv iw⟩
  · exact Or.inr ⟨bw,(C.b_frontier G r an uv bw).mpr
      (mo _ ((C.b_frontier G r an up bw).mp ch))⟩

theorem between_arms {u v : Tree} (lo : C.Lower G r u) (up : C.Upper G r v)
    (w : V) (hot : C.Hot G r u w) : C.Hot G r v w := by
  rcases hot with ⟨iw,_⟩|⟨bw,ch⟩
  · exact Or.inl ⟨iw,C.no_u G r up iw⟩
  · exact False.elim (C.no_b G r lo bw ch)

omit [DecidableEq E] in
theorem meet {u : Tree} (lo : C.Lower G r u) (up : C.Upper G r u) : u = T := by
  funext i
  apply Classical.byContradiction
  intro ne
  exact Nat.not_lt_of_ge (up i (Ne.symm ne)) (lo i (Ne.symm ne)).2

/-- Two listings on the same fibre.  The first starts at the prescribed
    tree Y. Its last tree is the start of the second listing, along which
    all tail attachments switch sides monotonically. -/
theorem arm_orders :
    ∃ (P V' : List Tree) (z : Tree),
      FibreOrder G r x f P ∧ P.head? = some Y ∧ P.getLast? = some z ∧
      FibreOrder G r x f V' ∧ V'.head? = some z ∧
      V'.Pairwise (fun u v => ∀ w, C.Hot G r u w → C.Hot G r v w) := by
  obtain ⟨s,an⟩ := C.anchor G r
  obtain ⟨L,o⟩ := C.u_order G r (d x.val)
  obtain ⟨I,R,ir,ob⟩ := C.b_order G r an
  obtain ⟨P,hp,np,ap,pm⟩ := C.upper_prefix G r an
  obtain ⟨U,rfl⟩ := List.head?_eq_some_iff.mp (show L.head? = some T from o.hd)
  have lm := fun u => (o.mem u).trans (C.u_arm G r an u)
  have rm := fun u => (ob.mem u).trans (C.b_legal G r an ir u)
  have um : ∀ u, u ∈ U ↔ Fibre G r x f u ∧ C.Lower G r u ∧ u ≠ T := by
    intro u
    constructor
    · intro m
      obtain ⟨v,lo⟩ := (lm u).mp (List.mem_cons_of_mem _ m)
      exact ⟨v,lo,fun eq => (List.nodup_cons.mp o.nd).1 (eq ▸ m)⟩
    · rintro ⟨v,lo,ne⟩
      exact (List.mem_cons.mp ((lm u).mpr ⟨v,lo⟩)).resolve_left ne
  have pf : FibreOrder G r x f (P ++ T::U) := by
    refine ⟨List.pairwise_append.mpr ⟨np,o.nd,?_⟩,attach_chain ap o.hd o.adj,?_⟩
    · intro i mi j mj eq
      subst j
      exact ((pm i).mp mi).2.2 (C.meet G r ((lm i).mp mj).2 ((pm i).mp mi).2.1)
    intro i
    rw [List.mem_append,pm,lm]
    constructor
    · exact fun h => h.elim And.left And.left
    intro v
    rcases C.partition G r v with lo|up
    · exact Or.inr ⟨v,lo⟩
    by_cases eq : i = T
    · subst i;exact Or.inr ⟨v,fun _ ne => False.elim (ne rfl)⟩
    · exact Or.inl ⟨v,up,eq⟩
  have ur : U.reverse.Nodup := List.pairwise_reverse.mpr
    ((List.nodup_cons.mp o.nd).2.imp fun ne => Ne.symm ne)
  have ar := adjacent_reverse (fun _ _ => exchange_symm G r) _ o.adj
  rw [List.reverse_cons] at ar
  have vf : FibreOrder G r x f (U.reverse ++ R) := by
    refine ⟨List.pairwise_append.mpr ⟨ur,ob.nd,?_⟩,attach_chain ar ob.hd ob.adj,?_⟩
    · intro i mi j mj eq
      subst j
      obtain ⟨_,lo,ne⟩ := (um i).mp (List.mem_reverse.mp mi)
      exact ne (C.meet G r lo ((rm i).mp mj).2)
    intro i
    rw [List.mem_append,List.mem_reverse,um,rm]
    constructor
    · exact fun h => h.elim And.left And.left
    intro v
    rcases C.partition G r v with lo|up
    · by_cases eq : i = T
      · subst i;exact Or.inr ⟨v,fun _ ne => False.elim (ne rfl)⟩
      · exact Or.inl ⟨v,lo,eq⟩
    exact Or.inr ⟨v,up⟩
  have endL := List.getLast?_eq_getLast (List.cons_ne_nil T U)
  refine ⟨_,_,_,pf,by rw [List.head?_append,hp];rfl,
    by rw [List.getLast?_append,endL];rfl,vf,?_,?_⟩
  · rw [← endL,← List.head?_reverse,List.reverse_cons,List.head?_append,
      List.head?_append,(show R.head? = some T from ob.hd)]
    rfl
  apply List.pairwise_append.mpr
  refine ⟨List.pairwise_reverse.mpr ?_,?_,?_⟩
  · apply List.Pairwise.imp_of_mem _ (List.pairwise_cons.mp o.mono).2
    intro i j mi mj mo
    exact C.from_bottom G r ((um i).mp mi).2.1 ((um j).mp mj).2.1 mo
  · apply List.Pairwise.imp_of_mem _ ob.mono
    intro i j mi mj mo
    exact C.towards_top G r an ((rm i).mp mi).2 ((rm j).mp mj).2 mo
  · intro i mi j mj
    exact C.between_arms G r ((um i).mp (List.mem_reverse.mp mi)).2.1 ((rm j).mp mj).2

end CutFrame
end Knuth
#print axioms Knuth.CutFrame.arm_orders

