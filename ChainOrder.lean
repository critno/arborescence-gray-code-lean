import SpineBook
set_option autoImplicit false
namespace Knuth.SpineBook
variable {V E : Type} {G : Digraph V E} {r : V} [DecidableEq V]
local notation "Tree" => ParentMap G r
local notation "Head" => {y : V // y ≠ r}
variable (K : SpineBook G r)

def FiniteAt (G : Digraph V E) (r : V) : Prop :=
  ∀ i : {y : V // y ≠ r}, Listed (fun _ : {d : E // G.head d = i.val} => True)

omit [DecidableEq V] in
theorem weaken {I J : List Head} {a : Tree} (ha : K.Legal I a) (sub : ∀ i ∈ I, i ∈ J) :
    K.Legal J a := fun i h => ⟨sub i (ha i h).1,(ha i h).2⟩

omit [DecidableEq V] in
theorem bare_order : K.Order [] [K.base] := by
  refine ⟨rfl,by simp,trivial,?_,by simp⟩
  intro a
  rw [List.mem_singleton]
  exact ⟨fun e => e.symm ▸ K.legal_base [],fun h => funext (fun i => K.outside h (by simp))⟩

/-- Extend the suffix Hamilton path at one earlier position. The old
    ordering is an actual prefix, not merely a set of reachable rows. -/
theorem grow (finite : FiniteAt G r) (I : List Head) (i : Head)
    (early : ∀ j ∈ I, K.rank i < K.rank j)
    (L : List Tree) (old : K.Order I L) :
    ∃ tail : List Tree, K.Order (i::I) (L ++ tail) := by
  classical
  have low := K.new_low early
  have df : ∀ a ∈ L, a i = K.base i := fun a m => K.outside ((old.mem a).mp m) low
  have mono : L.Pairwise (fun a b => ∀ g, K.Enabled i a g → K.Enabled i b g) :=
    old.mono.imp fun h _ en => ⟨en.1,fun k t => h k (en.2 k t)⟩
  obtain ⟨P,pn,pa,pm,_,pt⟩ := Strips.clique_strip (Exchange G r) (K.Enabled i)
    (fun _ => (finite i).restrict (fun _ _ => trivial)) L old.nd old.adj mono (K.base i)
  let add := fun p : Tree × {d : E // G.head d = i.val} => replace G r p.1 i p.2
  have inj : ∀ a ∈ P, ∀ b ∈ P, add a = add b → a = b := by
    intro a ha b hb eq
    apply Prod.ext
    · funext j
      by_cases ji : j = i
      · subst j
        exact (df a.1 ((pm a).mp ha).1).trans (df b.1 ((pm b).mp hb).1).symm
      exact (replace_away G r a.1 i a.2 j ji).symm.trans
        ((congrFun eq j).trans (replace_away G r b.1 i b.2 j ji))
    exact (replace_at G r a.1 i a.2).symm.trans
      ((congrFun eq i).trans (replace_at G r b.1 i b.2))
  have an := nodup_map_mem P add pn inj
  have aa : Adjacent (Exchange G r) (P.map add) := by
    apply adjacent_map_mem add P pa
    rintro ⟨a,g⟩ ha ⟨b,h⟩ hb ex
    rcases ex with ⟨step,e⟩ | ⟨e,ne⟩
    · change g = h at e
      subst h
      exact shared_replace_move G r i a b g step
        ((df a ((pm _).mp ha).1).trans (df b ((pm _).mp hb).1).symm)
    · change a = b at e
      subst b
      refine ⟨i,?_,?_⟩
      · change (replace G r a i g i).val ≠ (replace G r a i h i).val
        rw [replace_at,replace_at]
        exact fun e => ne (Subtype.ext e)
      · intro j ji
        exact congrArg Subtype.val
          ((replace_away G r a i g j ji).trans (replace_away G r a i h j ji).symm)
  let tail := (P.map add).reverse
  have tn : tail.Nodup := List.pairwise_reverse.mpr (an.imp fun h => Ne.symm h)
  have ta : Adjacent (Exchange G r) tail := adjacent_reverse (fun _ _ => exchange_symm G r) _ aa
  have tm : ∀ a, a ∈ tail ↔ K.Legal (i::I) a ∧ a i ≠ K.base i := by
    intro a
    rw [show tail = (P.map add).reverse from rfl,List.mem_reverse,List.mem_map]
    constructor
    · rintro ⟨p,hp,rfl⟩
      obtain ⟨m,en⟩ := (pm p).mp hp
      exact ⟨K.add_change early p.1 ((old.mem _).mp m) p.2 en,
        fun eq => en.1 ((replace_at G r p.1 i p.2).symm.trans eq)⟩
    · rintro ⟨ha,ne⟩
      rcases K.old_or_new early a ha with h|⟨b,h,en,e⟩
      · exact False.elim (ne (K.outside h low))
      exact ⟨(b,a i),(pm _).mpr ⟨(old.mem b).mpr h,en⟩,e⟩
  have all : ∀ a, a ∈ L ++ tail ↔ K.Legal (i::I) a := by
    intro a
    rw [List.mem_append,old.mem,tm]
    constructor
    · exact fun h => h.elim (fun t => K.weaken t (fun _ m => List.mem_cons_of_mem _ m)) And.left
    · intro ha
      rcases K.old_or_new early a ha with h|⟨_,_,en,_⟩
      · exact Or.inl h
      · exact Or.inr ⟨ha,en.1⟩
  have upstream : ∀ a ∈ L ++ tail, ∀ b ∈ tail, ∀ h, K.Active a h → K.Active b h := by
    rintro a ha b hb h ⟨j,jh,jn⟩
    have m := (((all a).mp ha) j jn).1
    have ij : K.rank i ≤ K.rank j := by
      rcases List.mem_cons.mp m with eq | mm
      · subst j; exact Nat.le_refl _
      · exact Nat.le_of_lt (early j mm)
    exact ⟨i,Nat.le_trans ij jh,((tm b).mp hb).2⟩
  refine ⟨tail,by rw [List.head?_append,old.hd];rfl,
    List.pairwise_append.mpr ⟨old.nd,tn,fun a am b bm e =>
      ((tm b).mp bm).2 (e ▸ df a am)⟩,adjacent_append _ _ old.adj ta ?_,all,
    List.pairwise_append.mpr ⟨old.mono,?_,?_⟩⟩
  · intro a t la ht
    change (P.map add).reverse.head? = some t at ht
    rw [List.head?_reverse,List.getLast?_map] at ht
    cases he : P.getLast? with
    | none => rw [he] at ht; cases ht
    | some p =>
      rw [he] at ht
      have eq := Option.some.inj (la.symm.trans (pt p he))
      have te : add p = t := Option.some.inj ht
      subst t
      subst a
      have m := (pm p).mp (List.mem_of_getLast? he)
      exact exchange_replace G r p.1 i p.2 (fun h =>
        m.2.1 ((Subtype.ext h).symm.trans (df p.1 m.1)))
  · exact tn.imp_of_mem fun ha hb _ => upstream _ (List.mem_append_right L ha) _ hb
  · exact fun a ha => upstream a (List.mem_append_left tail ha)

/-- All legal configurations, with each forced-default prefix appearing
    as an initial interval of the output ordering. -/
theorem chain_order (finite : FiniteAt G r) (I : List Head)
    (sorted : I.Pairwise (fun i j => K.rank i < K.rank j)) :
    ∃ L, K.Order I L := by
  induction I with
  | nil => exact ⟨_,K.bare_order⟩
  | cons i I ih =>
    obtain ⟨early,s⟩ := List.pairwise_cons.mp sorted
    obtain ⟨L,h⟩ := ih s
    obtain ⟨tail,t⟩ := K.grow finite I i early L h
    exact ⟨_,t⟩

theorem extend_order (finite : FiniteAt G r) (I J : List Head)
    (sorted : (I ++ J).Pairwise (fun i j => K.rank i < K.rank j))
    (L : List Tree) (old : K.Order J L) :
    ∃ tail : List Tree, K.Order (I ++ J) (L ++ tail) := by
  induction I with
  | nil => exact ⟨[],by simpa⟩
  | cons i I ih =>
    obtain ⟨early,s⟩ := List.pairwise_cons.mp sorted
    obtain ⟨t,ext⟩ := ih s
    obtain ⟨tail,e⟩ := K.grow finite (I ++ J) i early _ ext
    exact ⟨t ++ tail,by rw [← List.append_assoc];exact e⟩

end Knuth.SpineBook
#print axioms Knuth.SpineBook.chain_order
#print axioms Knuth.SpineBook.extend_order

