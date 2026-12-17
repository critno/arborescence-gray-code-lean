import MainGate
set_option autoImplicit false
namespace Knuth
variable {V E : Type} (G : Digraph V E) (r : V) [DecidableEq V] [DecidableEq E]
local notation "Tree" => ParentMap G r
local notation "Head" => {y : V // y ≠ r}


variable {vs : List V} {n : Nat} {p : List E} {x : {y : V // y ≠ r}}
variable {e f : {d : E // G.head d = x.val}} {Q : List (ParentMap G r)} {Y q T : ParentMap G r}
variable {b : {y : V // y ≠ r}}
namespace CutFrame
variable (C : CutFrame G r vs n p x e f Q Y q T b)
include C
local notation "d" => C.rank G r
local notation "dT" => validDepth G r T (And.left (C.vt G r))


local notation "I" => C.main G r

theorem columns :
    ∃ L, SpineBook.Starts (ProductMove (Exchange G r) (Exchange G r)) (fun p =>
      Fibre G r x f p.1 ∧ On G r T I p.2 ∧ Valid G r (graft p.1 I p.2)) (Y,T) L := by
  obtain ⟨s,an⟩ := C.anchor G r
  obtain ⟨P,L,z,pf,ph,pl,lf,lh,hot⟩ := C.arm_orders G r
  have tag : L.Pairwise (fun v w => ∀ y, C.hotTag G r v y = true → C.hotTag G r w y = true) := by
    apply List.Pairwise.imp _ hot
    intro v w up y a
    exact (C.hot_iff G r _ _).mpr (up _ ((C.hot_iff G r _ _).mp a))
  obtain ⟨F,o⟩ := (C.main_gate G r an).all_rows (Exchange G r) (C.hotTag G r) ph pl pf.nd pf.adj
    lh lf.nd lf.adj (fun v => (pf.mem v).trans (lf.mem v).symm)
    (fun v _ => C.main_eligible G r an v) tag
  refine ⟨F,o.hd,o.nd,o.adj,?_⟩
  intro a
  rw [o.mem,lf.mem]
  exact ⟨fun h => ⟨h.1,(C.main_legal G r an h.1 _).mp h.2⟩,
    fun h => ⟨h.1,(C.main_legal G r an h.1 _).mpr h.2⟩⟩

theorem fixed_tag {u : Tree} (vu : Fibre G r x f u) (i : Head) (im : i ∈ I) : u i = T i := by
  have hi := (C.in_main G r i).mp im
  exact (C.fixed G r vu hi).trans (C.fixed G r (C.vt G r) hi).symm

theorem keep_row {u : Tree} (vu : Fibre G r x f u) : graft u I T = u := by
  funext i
  by_cases im : i ∈ I
  · simp only [graft,if_pos im,C.fixed_tag G r vu i im]
  · simp only [graft,if_neg im]

theorem row_move {u v : Tree} (vu : Fibre G r x f u) (vv : Fibre G r x f v)
    (a : Tree) (ex : Exchange G r u v) : Exchange G r (graft u I a) (graft v I a) := by
  obtain ⟨i,ne,same⟩ := ex
  have off : i ∉ I := by
    intro m
    exact ne (congrArg Subtype.val ((C.fixed_tag G r vu i m).trans (C.fixed_tag G r vv i m).symm))
  exact graft_step G r u v I i a off ⟨fun eq => ne (congrArg Subtype.val eq),
    fun j ji => Subtype.ext (same j ji)⟩

theorem build :
    ∃ L, ListsAll G r p L := by
  obtain ⟨L,o⟩ := C.columns G r
  let F : Tree × Tree → Tree := fun a => graft a.1 I a.2
  refine ⟨L.map F,?_,?_,?_,?_⟩
  · refine nodup_map_mem _ _ o.nd ?_
    rintro ⟨u,a⟩ mu ⟨v,c⟩ mv eq
    obtain ⟨vu,onA,_⟩ := (o.mem _).mp mu
    obtain ⟨vv,onB,_⟩ := (o.mem _).mp mv
    change graft u I a = graft v I c at eq
    have same : u = v := by
      funext i
      by_cases im : i ∈ I
      · exact (C.fixed_tag G r vu i im).trans (C.fixed_tag G r vv i im).symm
      · simpa only [graft,if_neg im] using congrFun eq i
    have back := congrArg (graft T I) eq
    rw [graft_back _ _ _ _ onA,graft_back _ _ _ _ onB] at back
    exact Prod.ext same back
  · intro t
    rw [List.mem_map]
    constructor
    · rintro ⟨z,h,rfl⟩
      exact ((o.mem _).mp h).2.2
    · intro vt
      let u := graft t I T
      let a := graft T I t
      have restore : graft u I a = t := by
        funext i
        by_cases im : i ∈ I <;> simp only [u,a,graft,im,if_true,if_false]
      refine ⟨(u,a),(o.mem _).mpr ⟨C.original_state G r _ vt,graft_on _ _ _,?_⟩,restore⟩
      exact restore.symm ▸ vt
  · refine adjacent_map_mem _ _ o.adj ?_
    rintro ⟨u,a⟩ mu ⟨v,c⟩ mv edge
    obtain ⟨vu,onA,_⟩ := (o.mem _).mp mu
    obtain ⟨vv,onB,_⟩ := (o.mem _).mp mv
    rcases edge with ⟨move,eq⟩|⟨eq,move⟩
    · change a = c at eq;subst c
      exact C.row_move G r vu vv a move
    · change u = v at eq;subst v
      exact graft_flip T u I _ _ onA onB move
  · have h : (L.map F).head? = some Y := by
      rw [List.head?_map,o.hd]
      exact congrArg some (C.keep_row G r (C.vy G r))
    obtain ⟨rest,eq⟩ := List.head?_eq_some_iff.mp h
    exact ⟨Y,rest,eq,C.split.path⟩

end CutFrame

theorem FailureSplit.heavy {vs : List V} {n : Nat} {p : List E} {x : Head}
    {e f : {a : E // G.head a = x.val}} {Q : List Tree} {Y q : Tree}
    (B : FailureSplit G r vs n p x e f Q Y q) (sp : IsSpanning G r p)
    (heavy : Heavy G r Y x) : False := by
  obtain ⟨T,b,C⟩ := heavy_frame G r B sp heavy
  exact B.fail.bad (C.build G r)

end Knuth
#print axioms Knuth.FailureSplit.heavy

