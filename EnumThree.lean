import Increment
import Deck
import ThreeFrames
set_option autoImplicit false
namespace Knuth.SpineBook
variable {V E : Type} {G : Digraph V E} {r : V} [DecidableEq V]
local notation "Tree" => ParentMap G r
local notation "Head" => {y : V // y ≠ r}
variable (K : SpineBook G r)

omit [DecidableEq V] in
theorem split_sorted {A : Type} (rank : A → Nat) (s : Nat) (I : List A)
    (sorted : I.Pairwise fun i j => rank i < rank j) :
    ∃ L H, I = L ++ H ∧ (∀ i ∈ L, rank i ≤ s) ∧ (∀ i ∈ H, s < rank i) := by
  induction I with
  | nil => exact ⟨[],[],rfl,by simp,by simp⟩
  | cons x I ih =>
    obtain ⟨les,ord⟩ := List.pairwise_cons.mp sorted
    by_cases hx : rank x ≤ s
    · obtain ⟨L,H,eq,l,h⟩ := ih ord
      refine ⟨x::L,H,by rw [eq];rfl,?_,h⟩
      intro i m
      rcases List.mem_cons.mp m with e|m
      · subst i;exact hx
      exact l i m
    · refine ⟨[],x::I,rfl,by simp,?_⟩
      intro i m
      rcases List.mem_cons.mp m with e|m
      · subst i;omega
      exact Nat.lt_trans (Nat.lt_of_not_ge hx) (les i m)

omit [DecidableEq V] in
theorem only_high {L H : List Head} {s t : Nat} {m : E → Bool} {seq : List Tree}
    (ok : K.Eligible (L ++ H) s m) (high : ∀ j ∈ H, s < K.rank j)
    (old : K.Order H seq) :
    (K.raised m t).Order H seq ∧ (K.increment m s t).Order H seq := by
  have un : ∀ i ∈ H, ∀ g : {d : E // G.head d = i.val}, m g.val ≠ true :=
    fun i im g tag => Nat.not_le_of_gt (high i im) (ok i (List.mem_append_right _ im) g tag).1
  constructor
  · refine K.order_transport _ rfl rfl ?_ old
    intro i im
    funext g
    simp only [raised,if_neg (un i im g)]
  · refine K.order_transport _ rfl rfl ?_ old
    intro i im
    funext g
    simp only [increment,if_neg (un i im g),if_neg (Nat.not_le_of_gt (high i im))]

omit [DecidableEq V] in
theorem extra_iff {L H : List Head} {s t : Nat} {m : E → Bool} {seq extra : List Tree}
    (low : ∀ i ∈ L, K.rank i ≤ s) (high : ∀ j ∈ H, s < K.rank j)
    (inj : ∀ i ∈ L ++ H, ∀ j ∈ L ++ H, K.rank i = K.rank j → i = j)
    (ok : K.Eligible (L ++ H) s m)
    (old : (K.increment m s t).Order H seq)
    (inc : (K.increment m s t).Order (L ++ H) (seq ++ extra)) (a : Tree) :
    a ∈ extra ↔ (K.raised m t).Legal (L ++ H) a ∧ ¬K.Legal (L ++ H) a := by
  classical
  let D := K.increment m s t
  have sh : a ∈ seq ↔ D.Legal (L ++ H) a ∧ ¬K.Active a s :=
    (old.mem a).trans (D.high_iff low high)
  rw [← K.increment_rule ok inj]
  constructor
  · intro h
    have l := (inc.mem a).mp (List.mem_append_right _ h)
    exact ⟨l,Classical.byContradiction fun no =>
      (List.pairwise_append.mp inc.nd).2.2 _ (sh.mpr ⟨l,no⟩) _ h rfl⟩
  · rintro ⟨l,act⟩
    exact (List.mem_append.mp ((inc.mem a).mpr l)).resolve_left (fun hit => (sh.mp hit).2 act)

def edition (m m' : E → Bool) (t : Nat) : Deck → SpineBook G r
  | .low => K
  | .mid => K.raised m' t
  | .high => K.raised (fun d => m d || m' d) t

/-- The ordering on high coordinates is common to all three editions.
    Use its final row as a single attachment point for three extensions.
    The middle extension carries exactly the new (second-colour) states. -/
theorem enum_three {m m' : E → Bool} {s t : Nat}
    (finite : FiniteAt G r) (I : List Head) (sorted : I.Pairwise fun i j => K.rank i < K.rank j)
    (ok : K.Eligible I s m) (ok' : K.Eligible I s m')
    (st : s ≤ t) (dis : ∀ d, m d = true → m' d ≠ true) :
    ∃ out : List (Deck × Tree), out.Nodup ∧
      Adjacent (ProductMove Deck.Edge (Exchange G r)) out ∧
      (∀ i a, (i,a) ∈ out ↔ (K.edition m m' t i).Legal I a) ∧
      ∃ d, out.head? = some (d,K.base) := by
  classical
  obtain ⟨L,H,rfl,low,high⟩ := split_sorted K.rank s I sorted
  have inj := sorted_inj sorted
  obtain ⟨seq,old⟩ := K.chain_order finite H (List.pairwise_append.mp sorted).2.1
  obtain ⟨c,pref,rfl⟩ : ∃ c pref, seq = pref ++ [c] := by
    cases h : seq.getLast? with
    | none =>
      have eq := List.getLast?_eq_none_iff.mp h
      have e := old.hd
      simp [eq] at e
    | some c => exact ⟨c,List.getLast?_eq_some_iff.mp h⟩
  obtain ⟨core,co⟩ := K.extend_order finite L H sorted _ old
  obtain ⟨top,to'⟩ := (K.raised m t).extend_order finite L H sorted _
    (K.only_high (t := t) ok high old).1
  have ex := (K.only_high (t := t) ok' high old).2
  obtain ⟨extra,eo⟩ := (K.increment m' s t).extend_order finite L H sorted _ ex
  have extra_m := K.extra_iff low high inj ok' ex eo
  rw [← List.append_cons] at co to'
  have ec : ∀ x ∈ extra, x ∉ c::core := fun x h hit =>
    ((extra_m x).mp h).2 ((co.mem x).mp (List.mem_append_right _ hit))
  have et : ∀ x ∈ extra, x ∉ c::top := by
    intro x h hit
    have h' := (extra_m x).mp h
    exact h'.2 ((K.intersection_law ok ok' st dis x).mp
      ⟨(to'.mem x).mp (List.mem_append_right _ hit),h'.1⟩)
  obtain ⟨out,nd,adj,mem,hd⟩ := Deck.three_layers (fun _ _ => exchange_symm G r)
    pref (c::core) extra (c::top) c K.base rfl rfl old.hd
      co.nd co.adj to'.nd to'.adj eo.nd eo.adj ec et
  refine ⟨out,nd,adj,?_,hd⟩
  intro i a
  rw [mem]
  cases i with
  | low => exact co.mem a
  | mid =>
    change (a ∈ pref ++ c::core ∨ a ∈ extra) ↔ (K.raised m' t).Legal _ a
    rw [co.mem,extra_m]
    exact ⟨fun h => h.elim (K.baseline ok' st) And.left,fun h =>
      if v : K.Legal (L ++ H) a then Or.inl v else Or.inr ⟨h,v⟩⟩
  | high =>
    change (a ∈ pref ++ c::top ∨ a ∈ extra) ↔ (K.raised (fun d => m d || m' d) t).Legal _ a
    rw [to'.mem,extra_m,K.union_law ok ok' st inj]
    constructor
    · exact fun h => h.imp_right And.left
    · rintro (h|h)
      · exact Or.inl h
      by_cases v : K.Legal (L ++ H) a
      · exact Or.inl (K.baseline ok st v)
      exact Or.inr ⟨h,v⟩

end Knuth.SpineBook
#print axioms Knuth.SpineBook.enum_three

