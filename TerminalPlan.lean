import NonInitial
set_option autoImplicit false
namespace Knuth.Twins
open Frontier
universe u
variable {A : Type u} {R : A → A → Prop} {S U : List A} {Y X : A}

theorem terminal_plan_exists [DecidableEq A] (hd : S.head? = some Y) (hy : Y ∈ U)
    (hs : Adjacent R S) (sn : S.Nodup) : ∃ m : Plan R S U, ∀ t, S.getLast? = some t →
       ∃ x ∈ U, x ∈ S ∧ (m.box x).getLast? = some t := by
  classical
  let mark := fun x : A => decide (x ∈ U)
  have correct := partitionAnchors_correct mark S
  have first := partitionAnchors_first mark Y S hd (by simp [mark,hy])
  cases e : partitionAnchors mark S with
  | mk pre bs =>
    rw [e] at correct first
    change pre = [] at first
    subst pre
    obtain ⟨eq,anchors⟩ := correct
    simp only [List.nil_append] at eq
    have bn : (bs.flatMap blockRows).Nodup := eq.symm ▸ sn
    have key : (bs.map Prod.fst).Nodup := by
      rw [anchors]
      exact List.filter_sublist.nodup sn
    have unique : ∀ c ∈ bs, ∀ d ∈ bs, c.1 = d.1 → c = d := by
      rw [List.map_eq_flatMap] at key
      intro c hc d hd' e
      exact identify_block bs (fun z => [z.1]) key c.1 c hc d hd'
        List.mem_cons_self (List.mem_singleton.mpr e)
    have witness : ∀ y ∈ S, ∃ c ∈ bs, y ∈ blockRows c := by
      intro y hm
      exact List.mem_flatMap.mp (eq.symm ▸ hm)
    let pick := fun y => if h : y ∈ S then Classical.choose (witness y h) else (y,[])
    have pickOk : ∀ y ∈ S, pick y ∈ bs ∧ y ∈ blockRows (pick y) := by
      intro y hy
      simp only [pick,dif_pos hy]
      exact Classical.choose_spec (witness y hy)
    have use : ∀ y ∈ S, (pick y).1 ∈ U ∧ (pick y).1 ∈ S := by
      intro y hm
      have hit : (pick y).1 ∈ bs.map Prod.fst := List.mem_map.mpr ⟨_,(pickOk y hm).1,rfl⟩
      rw [anchors,List.mem_filter] at hit
      exact ⟨by simpa [mark] using hit.2,hit.1⟩
    have skip : ∀ y ∉ S, pick y = (y,[]) := by
      intro y h
      simp [pick,h]
    refine ⟨⟨fun y => (pick y).1,fun x => blockRows (pick x),use,
      fun y h => congrArg Prod.fst (skip y h),?_⟩,?_⟩
    case refine_2 =>
      intro t ht
      obtain ⟨z,hz,zt⟩ := find_last_block bs t (by rw [eq,ht])
      have mz : z.1 ∈ blockRows z := List.mem_cons_self
      have ms : z.1 ∈ S := eq ▸ List.mem_flatMap.mpr ⟨z,hz,mz⟩
      have mp := pickOk z.1 ms
      have he := identify_block bs blockRows bn z.1 (pick z.1) mp.1 z hz mp.2 mz
      have ux := (use z.1 ms).1
      rw [he] at ux
      exact ⟨z.1,ux,ms,by dsimp only;rw [he,zt]⟩
    intro x hx
    dsimp only
    by_cases m : x ∈ S
    · have ex : x ∈ bs.map Prod.fst := by rw [anchors]; simp [mark,m,hx]
      obtain ⟨d,hD,dx⟩ := List.mem_map.mp ex
      have me : x ∈ blockRows d := by simp [blockRows,dx]
      obtain ⟨hC,he⟩ := pickOk x m
      have eqC := identify_block bs blockRows bn x (pick x) hC d hD he me
      have xeq : (pick x).1 = x := (congrArg Prod.fst eqC).trans dx
      have block := block_properties bs blockRows R bn (eq.symm ▸ hs) _ hC
      refine ⟨by simp [blockRows,xeq],block.2,block.1,?_⟩
      intro y
      constructor
      · intro ym
        have sy : y ∈ S := by rw [← eq]; exact List.mem_flatMap.mpr ⟨_,hC,ym⟩
        obtain ⟨hF,hf⟩ := pickOk y sy
        rw [identify_block bs blockRows bn y (pick y) hF (pick x) hC hf ym,xeq]
      · intro he
        by_cases yy : y ∈ S
        · obtain ⟨hF,hf⟩ := pickOk y yy
          rw [← unique _ hF _ hC (he.trans xeq.symm)]
          exact hf
        · rw [skip y yy] at he
          exact (yy ((show y = x from he).symm ▸ m)).elim
    · rw [skip x m]
      refine ⟨rfl,by trivial,by simp [blockRows],?_⟩
      intro y
      change y ∈ [x] ↔ (pick y).1 = x
      rw [List.mem_singleton]
      by_cases yy : y ∈ S
      · exact ⟨fun e => (m (e ▸ yy)).elim,fun e => (m (e ▸ (use y yy).2)).elim⟩
      · rw [skip y yy]

theorem align_portions
    (R : A → A → Prop) (sym : ∀ x y, R x y → R y x) (isRow : A → Bool)
    (runs : List (Bool × List A)) (walk : List A) (q X : A)
    (good : ∀ c ∈ runs, c.2 ≠ [] ∧ ∀ y ∈ c.2, isRow y = c.1)
    (adj : Adjacent R (runs.flatMap Prod.snd)) (nd : (runs.flatMap Prod.snd).Nodup)
    (wh : walk.head? = some q) (we : walk.getLast? = some X)
    (wa : Adjacent R walk)
    (wm : ∀ x ∈ walk, x ∈ runs.flatMap Prod.snd ∧ isRow x = true) :
    ∃ route : List A, route.head? = some q ∧ route.getLast? = some X ∧
      Adjacent R route ∧ route.Nodup ∧
      (∀ x ∈ route, x ∈ runs.flatMap Prod.snd ∧ isRow x = true) ∧
      (∀ l, (true,l) ∈ runs → (∀ y ∈ walk, y ∉ l) → ∀ y ∈ route, y ∉ l) ∧
      Portions [] route runs := by
  classical
  let J := RunId runs
  let rows : J → List A := fun i => i.val
  have owner : ∀ x ∈ walk, ∃ i : J, x ∈ rows i := by
    intro x hx
    obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp (wm x hx).1
    have ef : c.1 = true := ((good c hc).2 x hm).symm.trans (wm x hx).2
    exact ⟨⟨c.2,by simpa [← ef] using hc⟩,hm⟩
  have qm : q ∈ walk := List.mem_reverse.mp (List.mem_of_getLast? (by simpa using wh))
  let init := Classical.choose (owner q qm)
  let f : A → J := fun x => if hx : x ∈ walk then Classical.choose (owner x hx) else init
  have fick : ∀ x ∈ walk, x ∈ rows (f x) := by
    intro x hx
    simp only [f,dif_pos hx]
    exact Classical.choose_spec (owner x hx)
  have fe := adjacent_map_mem (S := QuotientEdge rows R) f walk wa
    (fun x hx y hy h => ⟨x,fick x hx,y,fick y hy,h⟩)
  obtain ⟨ids,idh,idt,ida,idn,sub⟩ := simple_subwalk (QuotientEdge rows R) (walk.map f) (f q) (f X)
    (by simp [wh]) (by simp [we]) fe
  have each : ∀ i : J, (rows i).Nodup ∧ Adjacent R (rows i) :=
    fun i => block_properties runs Prod.snd R nd adj (true,i.val) i.property
  have dis : ∀ i j : J, i ≠ j → ∀ y ∈ rows i, y ∉ rows j := by
    intro i j ne y hi hj
    apply ne
    exact Subtype.ext (congrArg Prod.snd (identify_block runs Prod.snd nd y
      (true,i.val) i.property (true,j.val) j.property hi hj))
  obtain ⟨parts,pi,ph,pn,pa,pf,pl⟩ := lift_quotient_path rows R sym each dis ids idn ida
    (f q) (f X) q X idh idt (fick q qm) (fick X (List.mem_of_getLast? we))
  refine ⟨parts.flatMap Prod.snd,pf,pl,pa,pn,?_,?_,?_⟩
  · intro x hx
    obtain ⟨p,hp,m⟩ := List.mem_flatMap.mp hx
    have hy := interval_mem (ph p hp) m
    exact ⟨List.mem_flatMap.mpr ⟨(true,p.1.val),p.1.property,hy⟩,
      (good (true,p.1.val) p.1.property).2 x hy⟩
  · intro l hl off y hy yl
    obtain ⟨p,hp,m⟩ := List.mem_flatMap.mp hy
    have py := interval_mem (ph p hp) m
    have idm := sub p.1 (by rw [← pi]; exact List.mem_map.mpr ⟨p,hp,rfl⟩)
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp idm
    have eq' := identify_block runs Prod.snd nd y (true,p.1.val) p.1.property (true,l) hl py yl
    have lx := fick x hx
    rw [eq] at lx
    exact off x hx (by rw [← (show p.1.val = l from congrArg Prod.snd eq')]; exact lx)
  · have alln : ((([] : List (J × List A)) ++ parts).map Prod.fst).Nodup := pi.symm ▸ idn
    have pair := pair_portions rows [] parts dis (by simp) ph alln
    intro l hl
    exact pair.2 ⟨l,hl⟩

def Exposes (T : A) (d : List (Bool × A)) : Prop :=
  ∃ l r b, d = l ++ [(b,T),(!b,T)] ++ r

theorem expose_piece [DecidableEq A] (m : Plan R S U) (f : A → Bool) (v : List A)
    (t x : A) (xv : x ∈ v) (xs : x ∈ S) (et : (m.box x).getLast? = some t) :
    Exposes t (v.flatMap (piece m f)) := by
  obtain ⟨a,b,eq⟩ := split_point x v xv
  obtain ⟨p,q,e⟩ := excursion_last_rung (f x) (m.box x) t et
  refine ⟨a.flatMap (piece m f) ++ p,q ++ b.flatMap (piece m f),f x,?_⟩
  rw [eq,List.flatMap_append,List.flatMap_cons,show piece m f x =
      rungExcursion (f x) (m.box x) by simp [piece,xs],e]
  simp only [List.append_assoc]

#print axioms terminal_plan_exists
#print axioms align_portions
end Knuth.Twins

