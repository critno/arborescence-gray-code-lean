import Knuth
set_option autoImplicit false
namespace Knuth
universe u
variable {A : Type u}

def rungExcursion (b : Bool) (block : List A) : List (Bool × A) :=
  snake [b,!b] block

theorem excursion_head (b : Bool) (l : List A) :
    (rungExcursion b l).head? = l.head?.map (fun x => (b,x)) := by
  cases l <;> simp [rungExcursion,snake]

theorem excursion_last (b : Bool) (l : List A) :
    (rungExcursion b l).getLast? = l.head?.map (fun x => (!b,x)) := by
  cases l with
  | nil => simp [rungExcursion,snake]
  | cons x l =>
    change ((x::l).map (fun z => (b,z)) ++ ((x::l).reverse.map (fun z => (!b,z)) ++ [])).getLast? = _
    simp only [List.append_nil,List.getLast?_append,List.getLast?_map,
      List.getLast?_reverse,List.head?_cons,Option.map_some,Option.some_or]
    rfl

theorem excursion_mem (b : Bool) (l : List A) (p : Bool × A) :
    p ∈ rungExcursion b l ↔ p.2 ∈ l := by
  rw [rungExcursion,mem_snake]
  cases b <;> cases p.1 <;> simp

theorem excursion_nodup (b : Bool) (l : List A) (h : l.Nodup) :
    (rungExcursion b l).Nodup := by
  apply nodup_snake _ _ _ h
  cases b <;> decide

theorem excursion_adj (R : A → A → Prop) (sym : ∀ x y, R x y → R y x)
    (b : Bool) (l : List A) (h : Adjacent R l) :
    Adjacent (ProductMove Ne R) (rungExcursion b l) := by
  apply adjacent_snake sym _ _ _ h
  exact ⟨by cases b <;> decide,trivial⟩

def excursionPath (b : Bool) (blocks : List (A × List A)) : List (Bool × A) :=
  match blocks with
  | [] => []
  | (x,l)::bs => rungExcursion b (x::l) ++ excursionPath (!b) bs

theorem excursionPath_head (b : Bool) (blocks : List (A × List A)) :
    (excursionPath b blocks).head? = blocks.head?.map (fun p => (b,p.1)) := by
  cases blocks with
  | nil => rfl
  | cons x l => simp [excursionPath,List.head?_append,excursion_head]

theorem excursionPath_last (b : Bool) (blocks : List (A × List A)) :
    (excursionPath b blocks).getLast? =
      blocks.getLast?.map (fun p => (flipCount b blocks.length,p.1)) := by
  induction blocks generalizing b with
  | nil => rfl
  | cons x l ih =>
    cases l with
    | nil => simp [excursionPath,excursion_last,flipCount]
    | cons y l =>
      have m : ((y::l : List (A × List A))).getLast? ≠ none := by simp
      obtain ⟨z,hz⟩ := Option.ne_none_iff_exists'.mp m
      rw [excursionPath,List.getLast?_append,ih,hz,excursion_last]
      change _ = ((x :: y :: l).getLast?.map (fun p => (flipCount b (x::y::l).length,p.1)))
      rw [List.getLast?_cons_cons,hz]
      rfl

def blockRows (p : A × List A) : List A := p.1 :: p.2

theorem excursionPath_mem (b : Bool) (l : List (A × List A)) (p : Bool × A) :
    p ∈ excursionPath b l ↔ p.2 ∈ l.flatMap blockRows := by
  induction l generalizing b with
  | nil => simp [excursionPath]
  | cons c l ih =>
    rw [excursionPath,List.flatMap_cons,List.mem_append,List.mem_append,excursion_mem,ih]
    rfl

theorem excursionPath_nodup (b : Bool) (l : List (A × List A))
    (h : (l.flatMap blockRows).Nodup) : (excursionPath b l).Nodup := by
  induction l generalizing b with
  | nil => simp [excursionPath]
  | cons c l ih =>
    rw [List.flatMap_cons,List.Nodup,List.pairwise_append] at h
    rw [excursionPath,List.Nodup,List.pairwise_append]
    refine ⟨excursion_nodup b _ h.1,ih (!b) h.2.1,?_⟩
    intro x hx y hy eq
    subst y
    exact h.2.2 x.2 ((excursion_mem b _ x).1 hx) x.2 ((excursionPath_mem (!b) l x).1 hy) rfl

theorem excursionPath_adj (R : A → A → Prop) (sym : ∀ x y, R x y → R y x)
    (b : Bool) (l : List (A × List A)) (h : Adjacent R (l.map Prod.fst))
    (valid : ∀ c ∈ l, Adjacent R (blockRows c)) :
    Adjacent (ProductMove Ne R) (excursionPath b l) := by
  induction l generalizing b with
  | nil => trivial
  | cons c l ih =>
    cases l with
    | nil => simpa [excursionPath,blockRows] using excursion_adj R sym b _ (valid c (by simp))
    | cons d l =>
      rw [excursionPath]
      refine adjacent_append _ _ (excursion_adj R sym b _ (valid c (by simp)))
        (ih (!b) h.2 (fun z hz => valid z (List.mem_cons_of_mem _ hz))) ?_
      intro p q hp hq
      rw [excursion_last] at hp
      rw [excursionPath_head] at hq
      have p_eq : (!b,c.1) = p := by simpa using hp
      have q_eq : (!b,d.1) = q := by simpa using hq
      subst p
      subst q
      exact Or.inr ⟨rfl,h.1⟩

theorem flipCount_even (b : Bool) (k : Nat) : flipCount b (k+k) = b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show k+1+(k+1) = (k+k)+1+1 by omega]
    simp [flipCount,ih]

theorem even_anchor_splice (R : A → A → Prop) (sym : ∀ x y, R x y → R y x)
    (blocks : List (A × List A)) (rows : List A) (Y X : A)
    (perm : (blocks.flatMap blockRows).Perm rows) (nodup : rows.Nodup)
    (h : Adjacent R (blocks.map Prod.fst))
    (valid : ∀ c ∈ blocks, Adjacent R (blockRows c))
    (hy : (blocks.map Prod.fst).head? = some Y)
    (hx : (blocks.map Prod.fst).getLast? = some X)
    (odd : ∃ k, blocks.length = k+k+1) :
    ∃ p : List (Bool × A), p.head? = some (true,Y) ∧ p.getLast? = some (false,X) ∧
      Adjacent (ProductMove Ne R) p ∧ p.Nodup ∧ ∀ a, a ∈ p ↔ a.2 ∈ rows := by
  obtain ⟨k,hk⟩ := odd
  refine ⟨excursionPath true blocks,?_,?_,excursionPath_adj R sym true blocks h valid,
    excursionPath_nodup true blocks (perm.nodup_iff.mpr nodup),?_⟩
  · rw [excursionPath_head,List.head?_map] at *
    simpa [Option.map_map,Function.comp_def] using congrArg (Option.map (fun x => (true,x))) hy
  · rw [excursionPath_last,hk,flipCount,flipCount_even]
    rw [List.getLast?_map] at hx
    simpa [Option.map_map,Function.comp_def] using congrArg (Option.map (fun x => (false,x))) hx
  · intro a
    exact (excursionPath_mem true blocks a).trans (perm.mem_iff)

#print axioms even_anchor_splice
def partitionAnchors (mark : A → Bool) (l : List A) : List A × List (A × List A) :=
  match l with
  | [] => ([],[])
  | x::xs =>
      let (p,bs) := partitionAnchors mark xs
      if mark x then ([],(x,p)::bs) else (x::p,bs)

theorem partitionAnchors_correct (mark : A → Bool) (l : List A) :
    let (p,bs) := partitionAnchors mark l
    p ++ bs.flatMap blockRows = l ∧ bs.map Prod.fst = l.filter mark := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    cases hh : partitionAnchors mark xs with
    | mk p bs =>
      rw [hh] at ih
      cases hm : mark x <;> simp [partitionAnchors,hh,hm,blockRows,ih.1,ih.2]

theorem partitionAnchors_first (mark : A → Bool) (Y : A) (l : List A)
    (h : l.head? = some Y) (hy : mark Y = true) :
    (partitionAnchors mark l).1 = [] := by
  obtain ⟨p,rfl⟩ := List.head?_eq_some_iff.mp h
  cases e : partitionAnchors mark p
  simp [partitionAnchors,e,hy]

theorem blocks_adjacent (R : A → A → Prop) (bs : List (A × List A))
    (h : Adjacent R (bs.flatMap blockRows)) :
    ∀ c ∈ bs, Adjacent R (blockRows c) := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [List.flatMap_cons] at h
    have p := adjacent_append_parts _ _ h
    intro c hc
    rcases List.mem_cons.mp hc with he | hm
    · subst c; exact p.1
    · exact ih p.2.1 c hm

theorem align_anchor_order [DecidableEq A] (path : List A) (bs : List (A × List A))
    (hp : path.Nodup) (hn : (bs.map Prod.fst).Nodup)
    (covers : ∀ x, x ∈ path ↔ x ∈ bs.map Prod.fst) :
    ∃ cs : List (A × List A), cs.Perm bs ∧ cs.map Prod.fst = path := by
  induction path generalizing bs with
  | nil =>
    cases bs with
    | nil => exact ⟨[],List.Perm.nil,rfl⟩
    | cons b bs => exact False.elim (List.not_mem_nil ((covers b.1).mpr (by simp)))
  | cons x xs ih =>
    obtain ⟨b,hb,hbx⟩ := List.mem_map.mp ((covers x).1 List.mem_cons_self)
    obtain ⟨l,t,split⟩ := split_point b bs hb
    subst bs
    let rest := l ++ t
    have pp : (l ++ b::t).Perm (b::rest) := List.perm_middle
    have d := (pp.map Prod.fst).nodup_iff.mp hn
    rw [List.map_cons,List.nodup_cons] at d
    rw [List.nodup_cons] at hp
    have cm : ∀ z, z ∈ xs ↔ z ∈ rest.map Prod.fst := by
      intro z
      have orig := (covers z).trans ((pp.map Prod.fst).mem_iff)
      simp only [List.map_cons,List.mem_cons,hbx] at orig
      constructor
      · intro hz
        rcases orig.mp (Or.inr hz) with he | hm
        · exact False.elim (hp.1 (he ▸ hz))
        · exact hm
      · intro hz
        rcases orig.mpr (Or.inr hz) with he | hm
        · exact False.elim (d.1 (hbx.symm ▸ he ▸ hz))
        · exact hm
    obtain ⟨cs,p,e⟩ := ih rest hp.2 d.2 cm
    exact ⟨b::cs,(p.cons b).trans pp.symm,by simp [e,hbx]⟩

theorem excursion_last_rung (b : Bool) (l : List A) (t : A)
    (h : l.getLast? = some t) :
    ∃ p q, rungExcursion b l = p ++ [(b,t),(!b,t)] ++ q := by
  obtain ⟨l,rfl⟩ := List.getLast?_eq_some_iff.mp h
  refine ⟨l.map (fun x => (b,x)),l.reverse.map (fun x => (!b,x)),?_⟩
  simp [rungExcursion,snake,List.reverse_append,List.append_assoc]

theorem excursionPath_rung (b : Bool) (bs : List (A × List A)) (z : A × List A) (t : A)
    (mem : z ∈ bs) (h : (blockRows z).getLast? = some t) :
    ∃ p q f, excursionPath b bs = p ++ [(f,t),(!f,t)] ++ q := by
  induction bs generalizing b with
  | nil => cases mem
  | cons c cs ih =>
    rcases List.mem_cons.mp mem with he | hm
    · subst c
      obtain ⟨p,q,eq⟩ := excursion_last_rung b _ t h
      exact ⟨p,q ++ excursionPath (!b) cs,b,by simp [excursionPath,blockRows] at eq ⊢; simp [eq,List.append_assoc]⟩
    · obtain ⟨p,q,f,eq⟩ := ih (!b) hm
      refine ⟨rungExcursion b (blockRows c) ++ p,q,f,?_⟩
      simp [excursionPath,blockRows,eq,List.append_assoc]

theorem find_last_block (bs : List (A × List A)) (t : A)
    (h : (bs.flatMap blockRows).getLast? = some t) :
    ∃ z ∈ bs, (blockRows z).getLast? = some t := by
  induction bs with
  | nil => cases h
  | cons c cs ih =>
    cases hh : (cs.flatMap blockRows).getLast? with
    | none =>
      exact ⟨c,List.mem_cons_self,by simpa [List.flatMap_cons,List.getLast?_append,hh] using h⟩
    | some j =>
      have eq : j = t := by simpa [List.flatMap_cons,List.getLast?_append,hh] using h
      subst j
      obtain ⟨z,hz,p⟩ := ih hh
      exact ⟨z,List.mem_cons_of_mem _ hz,p⟩

theorem anchor_even_path_single_segment_rung [DecidableEq A]
    (R : A → A → Prop) (sym : ∀ x y, R x y → R y x)
    (rows path : List A) (Y X : A)
    (rowhd : rows.head? = some Y) (rowAdj : Adjacent R rows) (rowNo : rows.Nodup)
    (pHd : path.head? = some Y) (pLast : path.getLast? = some X)
    (pAdj : Adjacent R path) (pNo : path.Nodup)
    (pMem : ∀ x ∈ path, x ∈ rows)
    (parity : ∃ k, path.length = k+k+1) (T : A) (lastT : rows.getLast? = some T) :
    ∃ p : List (Bool × A), p.head? = some (true,Y) ∧ p.getLast? = some (false,X) ∧
      Adjacent (ProductMove Ne R) p ∧ p.Nodup ∧ (∀ a, a ∈ p ↔ a.2 ∈ rows) ∧
      ∃ left right f, p = left ++ [(f,T),(!f,T)] ++ right := by
  let mark : A → Bool := fun x => decide (x ∈ path)
  have mY : mark Y = true := by
    obtain ⟨l,e⟩ := List.head?_eq_some_iff.mp pHd
    simp [mark,e]
  have correct := partitionAnchors_correct mark rows
  have first := partitionAnchors_first mark Y rows rowhd mY
  cases ph : partitionAnchors mark rows with
  | mk pre bs =>
    rw [ph] at correct first
    change pre = [] at first
    subst pre
    obtain ⟨eq,anchors⟩ := correct
    simp only [List.nil_append] at eq
    have bNo : (bs.map Prod.fst).Nodup := by
      rw [anchors]
      exact List.filter_sublist.nodup rowNo
    have covers : ∀ x, x ∈ path ↔ x ∈ bs.map Prod.fst := by
      intro x
      rw [anchors,List.mem_filter]
      exact ⟨fun hx => ⟨pMem x hx,by simpa [mark]⟩,fun hx => by simpa [mark] using hx.2⟩
    obtain ⟨cs,per,keys⟩ := align_anchor_order path bs pNo bNo covers
    have valid : ∀ c ∈ cs, Adjacent R (blockRows c) :=
      fun c hc => blocks_adjacent R bs (eq.symm ▸ rowAdj) c (per.mem_iff.mp hc)
    have odd : ∃ k, cs.length = k+k+1 := by
      obtain ⟨k,hk⟩ := parity
      exact ⟨k, by simpa using (congrArg List.length keys).trans hk⟩
    obtain ⟨k,hk⟩ := odd
    have perm : (cs.flatMap blockRows).Perm rows :=
      (per.flatMap_right blockRows).trans (eq ▸ List.Perm.refl _)
    have hy : (cs.map Prod.fst).head? = some Y := keys.symm ▸ pHd
    have hx : (cs.map Prod.fst).getLast? = some X := keys.symm ▸ pLast
    refine ⟨excursionPath true cs,?_,?_,excursionPath_adj R sym true cs (keys.symm ▸ pAdj) valid,
      excursionPath_nodup true cs (perm.nodup_iff.mpr rowNo),?_ ,?_⟩
    · rw [excursionPath_head,List.head?_map] at *
      simpa [Option.map_map,Function.comp_def] using congrArg (Option.map (fun x => (true,x))) hy
    · rw [excursionPath_last,hk,flipCount,flipCount_even]
      rw [List.getLast?_map] at hx
      simpa [Option.map_map,Function.comp_def] using congrArg (Option.map (fun x => (false,x))) hx
    · intro a
      exact (excursionPath_mem true cs a).trans (perm.mem_iff)
    · obtain ⟨z,hz,zlast⟩ := find_last_block bs T (eq.symm ▸ lastT)
      exact excursionPath_rung true cs z T (per.mem_iff.mpr hz) zlast

#print axioms anchor_even_path_single_segment_rung
theorem insert_edge_excursion {S : A → A → Prop} (l q : List A) (u v : A) (detour : List A)
    (old : Adjacent S (l ++ [u,v] ++ q)) (on : (l ++ [u,v] ++ q).Nodup)
    (leg : Adjacent S (u :: (detour ++ [v]))) (dn : detour.Nodup)
    (disjoint : ∀ z ∈ detour, z ∉ l ++ [u,v] ++ q) :
    let out := l ++ (u :: (detour ++ [v])) ++ q
    Adjacent S out ∧ out.Nodup ∧
      out.head? = (l ++ [u,v] ++ q).head? ∧
      out.getLast? = (l ++ [u,v] ++ q).getLast? ∧
      ∀ z, z ∈ out ↔ z ∈ l ++ [u,v] ++ q ∨ z ∈ detour := by
  have oldParts := adjacent_append_parts (l ++ [u,v]) q old
  have oldLeft := adjacent_append_parts l [u,v] oldParts.1
  have midpointLast : (u :: (detour ++ [v])).getLast? = some v := by
    change ([u] ++ detour ++ [v]).getLast? = some v
    rw [List.getLast?_concat]
  have oldEnd : (l ++ [u,v]).getLast? = some v := by
    rw [show l ++ [u,v] = (l ++ [u]) ++ [v] by simp [List.append_assoc]]
    exact List.getLast?_concat
  have newEnd : (l ++ (u :: (detour ++ [v]))).getLast? = some v := by
    rw [List.getLast?_append,midpointLast]
    rfl
  have adjLeft : Adjacent S (l ++ (u :: (detour ++ [v]))) :=
    adjacent_append _ _ oldLeft.1 leg (fun x y hx hy => oldLeft.2.2 x y hx hy)
  have adj : Adjacent S (l ++ (u :: (detour ++ [v])) ++ q) :=
    adjacent_append _ _ adjLeft oldParts.2.1 (fun x y hx hy =>
      oldParts.2.2 x y (oldEnd.trans (newEnd.symm.trans hx)) hy)
  have oldEq : l ++ [u,v] ++ q = (l ++ [u]) ++ ([v] ++ q) := by simp [List.append_assoc]
  have newEq : l ++ (u :: (detour ++ [v])) ++ q =
      ((l ++ [u]) ++ detour) ++ ([v] ++ q) := by simp [List.append_assoc]
  refine ⟨adj,?_,?_,?_,?_⟩
  · rw [oldEq,List.Nodup,List.pairwise_append] at on
    rw [newEq,List.Nodup,List.pairwise_append,List.pairwise_append]
    refine ⟨⟨on.1,dn,?_⟩,on.2.1,?_⟩
    · intro x hx y hy eq
      subst y
      exact disjoint x hy (by rw [oldEq]; exact List.mem_append_left _ hx)
    · intro x hx y hy eq
      rcases List.mem_append.mp hx with h | h
      · exact on.2.2 x h y hy eq
      · subst y
        exact disjoint x h (by rw [oldEq]; exact List.mem_append_right _ hy)
  · simp [List.head?_append]
  · change (l ++ (u :: (detour ++ [v])) ++ q).getLast? = (l ++ [u,v] ++ q).getLast?
    rw [List.getLast?_append (l := l ++ (u :: (detour ++ [v]))), List.getLast?_append (l := l ++ [u,v]), newEnd, oldEnd]
  · intro z
    simp only [newEq,oldEq,List.mem_append]
    exact ⟨fun p => p.elim (fun h => h.elim (fun h => Or.inl (Or.inl h)) Or.inr)
      (fun h => Or.inl (Or.inr h)),
      fun p => p.elim (fun h => h.elim (fun h => Or.inl (Or.inl h)) Or.inr)
      (fun h => Or.inl (Or.inr h))⟩

#print axioms insert_edge_excursion
theorem parity_splice_with_separator_detour [DecidableEq A]
    (R : A → A → Prop) (sym : ∀ x y, R x y → R y x) (isRow : A → Bool)
    (rows path : List A) (Y X T : A)
    (rowhd : rows.head? = some Y) (rowAdj : Adjacent R rows) (rowNo : rows.Nodup)
    (allRow : ∀ x ∈ rows, isRow x = true)
    (pHd : path.head? = some Y) (pLast : path.getLast? = some X)
    (pAdj : Adjacent R path) (pNo : path.Nodup) (pMem : ∀ x ∈ path, x ∈ rows)
    (parity : ∃ k, path.length = k+k+1) (lastT : rows.getLast? = some T)
    (detour : List (Bool × A)) (dn : detour.Nodup)
    (disjoint : ∀ z ∈ detour, z.2 ∉ rows)
    (ha : Adjacent (SegmentMove isRow R) ((true,T) :: detour ++ [(false,T)])) :
    ∃ p : List (Bool × A), p.head? = some (true,Y) ∧ p.getLast? = some (false,X) ∧
      Adjacent (SegmentMove isRow R) p ∧ p.Nodup ∧
      ∀ a, a ∈ p ↔ a.2 ∈ rows ∨ a ∈ detour := by
  obtain ⟨p,hp₁,hp₂,hp₃,hp₄,hm,l,q,f,ep⟩ :=
    anchor_even_path_single_segment_rung R sym rows path Y X rowhd rowAdj rowNo pHd pLast
      pAdj pNo pMem parity T lastT
  have hs : Adjacent (SegmentMove isRow R) p := by
    rw [← List.map_id p]
    refine adjacent_map_mem (S := SegmentMove isRow R) id _ hp₃ ?_
    intro i hi j hj e
    change SegmentMove isRow R i j
    rcases e with h | h
    · exact Or.inl ⟨h.2,allRow _ ((hm i).mp hi),h.1⟩
    · exact Or.inr ⟨h.2,fun _ _ => h.1⟩
  have symSeg : ∀ a b, SegmentMove isRow R a b → SegmentMove isRow R b a := by
    intro a b e
    rcases e with h | h
    · exact Or.inl ⟨h.1.symm,h.1 ▸ h.2.1,Ne.symm h.2.2⟩
    · exact Or.inr ⟨sym _ _ h.1,fun h₁ h₂ => (h.2 h₂ h₁).symm⟩
  let exc := if f then detour else detour.reverse
  have excMem : ∀ z, z ∈ exc ↔ z ∈ detour := by
    intro z
    cases f <;> simp [exc]
  have excNd : exc.Nodup := by
    cases f
    · exact List.pairwise_reverse.mpr (dn.imp fun e => Ne.symm e)
    · exact dn
  have excAdj : Adjacent (SegmentMove isRow R) ((f,T) :: exc ++ [(!f,T)]) := by
    cases f
    · have h := adjacent_reverse symSeg ((true,T) :: detour ++ [(false,T)]) ha
      simpa [exc,List.reverse_append,List.append_assoc] using h
    · exact ha
  have dj : ∀ z ∈ exc, z ∉ l ++ [(f,T),(!f,T)] ++ q := by
    intro z h h'
    exact disjoint z ((excMem z).mp h) ((hm z).mp (ep.symm ▸ h'))
  obtain ⟨a,n,hd,tl,mem⟩ := insert_edge_excursion l q (f,T) (!f,T) exc
    (ep ▸ hs) (ep ▸ hp₄) excAdj excNd dj
  exact ⟨_,hd.trans (ep ▸ hp₁),tl.trans (ep ▸ hp₂),a,n,
    fun x => (mem x).trans (by rw [← ep,hm,excMem])⟩

#print axioms parity_splice_with_separator_detour
end Knuth
