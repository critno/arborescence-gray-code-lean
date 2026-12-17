import TwinLift
set_option autoImplicit false
namespace Knuth.Twins
open Frontier
universe u
variable {A : Type u} {R : A → A → Prop} {S : List A}

def indexRow (S : List A) (Z : A) (i : Nat) : A := S[i]?.getD Z

theorem index_lt (S : List A) (Z : A) (i : Nat) (hi : i < S.length) :
    indexRow S Z i = S[i] := by
  simp [indexRow,hi]

theorem index_end (S : List A) (Z : A) :
    indexRow S Z S.length = Z := by rw [indexRow,List.getElem?_eq_none (Nat.le_refl S.length)]; rfl

theorem index_start (S : List A) (Z Y : A) (h : S.head? = some Y) :
    indexRow S Z 0 = Y := by
  rw [List.head?_eq_getElem?] at h
  simp [indexRow,h]

theorem index_adj (Z : A) (adj : Adjacent R S) (i : Nat) (hi : i+1 < S.length) :
    R (indexRow S Z i) (indexRow S Z (i+1)) := by
  induction S generalizing i with
  | nil => simp at hi
  | cons x S ih =>
    cases S with
    | nil => simp at hi
    | cons y S =>
      cases i with
      | zero => exact adj.1
      | succ k =>
        exact ih adj.2 k (by simpa using hi)

theorem index_inj (Z : A) (nd : S.Nodup) (nz : Z ∉ S)
    (i j : Nat) (hi : i ≤ S.length) (hj : j ≤ S.length)
    (e : indexRow S Z i = indexRow S Z j) : i = j := by
  induction S generalizing i j with
  | nil => simp at hi hj;omega
  | cons x S ih =>
    have nn := List.nodup_cons.mp nd
    have nz' : Z ≠ x ∧ Z ∉ S := by simpa using nz
    have skip : ∀ k ≤ S.length, indexRow S Z k ≠ x := by
      intro k hk
      by_cases eq : k = S.length
      · rw [eq,index_end];exact nz'.1
      · rw [index_lt S Z k (by omega)]
        exact fun h => nn.1 (h ▸ List.getElem_mem (l := S) (show k < S.length by omega))
    simp only [List.length_cons] at hi hj
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j => exact (skip j (by omega) e.symm).elim
    | succ i =>
      cases j with
      | zero => exact (skip i (by omega) e).elim
      | succ j => exact congrArg Nat.succ (ih nn.2 nz'.2 i j (by omega) (by omega) e)

def Spliced (R : A → A → Prop) (isRow : A → Bool) (Q : List A)
    (start finish : Bool × A) : Prop :=
  ∃ L, Trip (SegmentMove isRow R) start finish L ∧ L.Nodup ∧
    ∀ a : Bool × A, a ∈ L ↔ a.2 ∈ Q ∧ (a.1 = true → isRow a.2 = true)

theorem Spliced.rev {isRow : A → Bool} {Q : List A} {start finish : Bool × A}
    (sym : ∀ a b, R a b → R b a) (p : Spliced R isRow Q start finish) :
    Spliced R isRow Q finish start := by
  obtain ⟨l,h,n,m⟩ := p
  exact ⟨l.reverse,⟨by rw [List.head?_reverse,h.finish],by rw [List.getLast?_reverse,h.start],
    adjacent_reverse (seg_symm isRow sym) _ h.adj⟩,List.pairwise_reverse.mpr (n.imp fun e => Ne.symm e),
    fun a => List.mem_reverse.trans (m a)⟩

/-- The complete two-disjoint-paths / separator alternative of §3.
    The input is the original, uncontracted physical path S ++ tail. There
    is no routing, cut, Menger or ladder oracle. The second branch certifies
    separation against every raw row walk, not only simple paths. -/
theorem splice_or_separator_all [DecidableEq A]
    (R : A → A → Prop) (sym : ∀ x y, R x y → R y x) (isRow : A → Bool)
    (S tail : List A) (Y X first Z : A)
    (sh : S.head? = some Y) (sx : X ∈ S) (xy : X ≠ Y)
    (sr : ∀ y ∈ S, isRow y = true)
    (th : tail.head? = some first) (sf : isRow first = false)
    (tz : tail.getLast? = some Z) (zr : isRow Z = true)
    (adj : Adjacent R (S ++ tail)) (nd : (S ++ tail).Nodup) :
    (∀ b c : Bool, Spliced R isRow (S ++ tail) (b,Y) (c,X)) ∨
    ∃ T left right, S = left ++ [T] ++ right ∧ X ∈ left ++ [T] ∧ T ≠ Y ∧
      ∀ v, v = Z ∨ v ∈ right → ∀ l, Trip R Y v l → (∀ y ∈ l, y ∈ S ++ tail ∧ isRow y = true) → T ∈ l := by
  classical
  obtain ⟨runs,e,alt,good⟩ := split_runs isRow tail
  subst tail
  let B := atoms S runs
  let Q := S ++ runs.flatMap Prod.snd
  have bn : (B.flatMap Prod.snd).Nodup := (atoms_cover S runs).symm ▸ nd
  have sn := (List.pairwise_append.mp nd).1
  have sa := (adjacent_append_parts _ _ adj).1
  have ZT := List.mem_of_getLast? tz
  have ZQ : Z ∈ Q := List.mem_append_right _ ZT
  have ZS : Z ∉ S := fun h => (List.pairwise_append.mp nd).2.2 Z h Z ZT rfl
  have ay := index_start S Z Y sh
  have az := index_end S Z
  obtain ⟨b,bn',bx⟩ := List.getElem_of_mem sx
  have ax : indexRow S Z b = X := (index_lt S Z b bn').trans bx
  have hb : 0 < b := Nat.pos_of_ne_zero (fun he => xy (ax.symm.trans (he.symm ▸ ay)))
  let M := indexRow S Z (S.length-1)
  have sm : S.getLast? = some M := by
    rw [List.getLast?_eq_getElem?]
    simp [M,indexRow,show S.length-1 < S.length by omega]
  have owner : ∀ x, x ∈ Q ∧ isRow x = true → ∃ i : Id S runs, x ∈ fiber i := by
    intro x h
    have hm : x ∈ B.flatMap Prod.snd := by rw [atoms_cover];exact h.1
    obtain ⟨k,hk,m⟩ := List.mem_flatMap.mp hm
    have ef : k.1 = true := ((atoms_rows isRow S runs sr good k hk).2 x m).symm.trans h.2
    exact ⟨⟨k.2,by simpa [← ef] using hk⟩,m⟩
  let fallback := Classical.choose (owner Z ⟨ZQ,zr⟩)
  let f : A → Id S runs := fun x =>
    if h : x ∈ Q ∧ isRow x = true then Classical.choose (owner x h) else fallback
  have hit : ∀ x, x ∈ Q ∧ isRow x = true → x ∈ fiber (f x) := by
    intro x h
    simp only [f,dif_pos h]
    exact Classical.choose_spec (owner x h)
  have singleton : ∀ x ∈ S, fiber (f x) = [x] := by
    intro x h
    have hi : (true,[x]) ∈ B := List.mem_append_left _ (List.mem_map.mpr ⟨x,h,rfl⟩)
    have e := identify_block B Prod.snd bn x (true,(f x).val) (f x).property (true,[x]) hi
      (hit x ⟨List.mem_append_left _ h,sr x h⟩) List.mem_cons_self
    exact congrArg Prod.snd e
  let s := fun i => f (indexRow S Z i)
  have inS : ∀ i < S.length, indexRow S Z i ∈ S := by
    intro i hi
    rw [index_lt S Z i hi]
    exact List.getElem_mem hi
  have own : ∀ i ≤ S.length, indexRow S Z i ∈ fiber (s i) := by
    intro i hi
    by_cases eq : i = S.length
    · subst i; unfold s; rw [az];exact hit _ ⟨ZQ,zr⟩
    · have m := inS i (by omega)
      exact hit _ ⟨List.mem_append_left _ m,sr _ m⟩
  have spine : Spine (QuotientEdge fiber R) s S.length := by
    constructor
    · intro i j hi hj he
      apply index_inj Z sn ZS i j hi hj
      by_cases lt : i < S.length
      · have m := own j hj
        rw [← he] at m
        change indexRow S Z j ∈ fiber (f (indexRow S Z i)) at m
        rw [singleton _ (inS i lt)] at m
        exact (List.mem_singleton.mp m).symm
      · by_cases lj : j < S.length
        · have m := own i hi
          rw [he] at m
          change indexRow S Z i ∈ fiber (f (indexRow S Z j)) at m
          rw [singleton _ (inS j lj)] at m
          exact List.mem_singleton.mp m
        · rw [show i = j by omega]
    · intro i hi
      exact ⟨_,own _ (by omega),_,own _ (by omega),index_adj Z sa i hi⟩
  have hY : Y ∈ fiber (s 0) := by simpa only [ay] using own 0 (by omega)
  have hX : X ∈ fiber (s b) := by simpa only [ax] using own b (by omega)
  have hM : M ∈ fiber (s (S.length-1)) := own _ (by omega)
  have hZ : Z ∈ fiber (s S.length) := by simpa only [az] using own S.length (by omega)
  rcases two_paths_or_separator_all spine hb bn' with (two|two) | ⟨t,bt,tn,sep⟩
  · left
    intro u v
    obtain ⟨p,q,pp,qq,pn,qn,pq,_,_⟩ := two
    exact atom_pair_splice R sym isRow S runs Y M first Z Y X u v sh sm sr good alt th sf tz
      adj nd (Or.inl rfl) _ _ _ _ hY hM hX hZ p q pp qq pn qn pq
  · left
    intro u v
    obtain ⟨p,q,pp,qq,pn,qn,pq,_,_⟩ := two
    exact Spliced.rev sym (atom_pair_splice R sym isRow S runs Y M first Z X Y v u sh sm sr good
      alt th sf tz adj nd (Or.inr rfl) _ _ _ _ hX hM hY hZ p q pp qq pn qn pq)
  · right
    let T := indexRow S Z t
    have pre : S.take (t+1) = S.take t ++ [T] := by
      rw [List.take_succ_eq_append_getElem tn]
      simp [T,index_lt _ _ t tn]
    refine ⟨T,S.take t,S.drop (t+1),?_,?_,?_,?_⟩
    · rw [← pre,List.take_append_drop]
    · rw [← pre]
      exact List.mem_iff_getElem?.mpr ⟨b,by rw [List.getElem?_take_of_lt (by omega),
        List.getElem?_eq_getElem bn',bx]⟩
    · intro e
      have := index_inj Z sn ZS t 0 (by omega) (by omega) (e.trans ay.symm)
      omega
    · intro v hv l ht hm
      have pos : ∃ i, t < i ∧ i ≤ S.length ∧ indexRow S Z i = v := by
        rcases hv with e | hv
        · exact ⟨S.length,tn,Nat.le_refl _,az.trans e.symm⟩
        · obtain ⟨j,hj⟩ := List.getElem?_of_mem hv
          have bound := (List.getElem?_eq_some_iff.mp hj).choose
          simp only [List.length_drop] at bound
          rw [List.getElem?_drop] at hj
          exact ⟨t+1+j,by omega,by omega,by simp [indexRow,hj]⟩
      obtain ⟨j,tj,jn,ev⟩ := pos
      have map : Trip (QuotientEdge fiber R) (s 0) (s j) (l.map f) := by
        refine ⟨by simp [s,ay,ht.start],by simp [s,ev,ht.finish],?_⟩
        exact adjacent_map_mem f l ht.adj
          (fun x hx y hy e => ⟨x,hit _ (hm _ hx),y,hit _ (hm _ hy),e⟩)
      obtain ⟨x,hx,e⟩ := List.mem_map.mp (sep j tj jn _ map)
      have m := hit x (hm x hx)
      rw [e] at m
      change x ∈ fiber (f (indexRow S Z t)) at m
      rw [singleton _ (inS t tn)] at m
      change indexRow S Z t ∈ l
      exact (List.mem_singleton.mp m) ▸ hx

theorem splice_or_separator [DecidableEq A]
    (R : A → A → Prop) (sym : ∀ x y, R x y → R y x) (isRow : A → Bool)
    (S tail : List A) (Y X first Z : A)
    (sh : S.head? = some Y) (sx : X ∈ S) (xy : X ≠ Y)
    (sr : ∀ y ∈ S, isRow y = true)
    (th : tail.head? = some first) (sf : isRow first = false)
    (tz : tail.getLast? = some Z) (zr : isRow Z = true)
    (adj : Adjacent R (S ++ tail)) (nd : (S ++ tail).Nodup) :
    (∀ b c : Bool, Spliced R isRow (S ++ tail) (b,Y) (c,X)) ∨
    ∃ T left right, S = left ++ [T] ++ right ∧ X ∈ left ++ [T] ∧ T ≠ Y ∧
      ∀ l, Trip R Y Z l → (∀ y ∈ l, y ∈ S ++ tail ∧ isRow y = true) → T ∈ l := by
  rcases splice_or_separator_all R sym isRow S tail Y X first Z sh sx xy sr th sf tz zr adj nd
    with win | ⟨T,left,right,e,m,n,h⟩
  · exact Or.inl win
  · exact Or.inr ⟨T,left,right,e,m,n,h Z (Or.inl rfl)⟩

#print axioms splice_or_separator
#print axioms splice_or_separator_all
end Knuth.Twins

