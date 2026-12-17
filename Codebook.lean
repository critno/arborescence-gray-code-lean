import EnumThree
set_option autoImplicit false
namespace Knuth
variable {V E : Type} (G : Digraph V E) (r : V) [DecidableEq V] [DecidableEq E]
local notation "Tree" => ParentMap G r
local notation "Head" => {y : V // y ≠ r}


def deckTree (Y X q : Tree) : Deck → Tree
  | .low => q
  | .mid => X
  | .high => Y

def deckLevel (p : List E) (dep : V → Nat) (a : Head) (s t : Nat) : Deck → V → Nat
  | .low => profile G r p dep a s s
  | .mid => profile G r p dep a s t
  | .high => profile G r p dep a t t

def tagLeft (a : Head) (d : E) : Bool := decide (G.tail d = a.val)
def tagRest (p : List E) (a : Head) (d : E) : Bool :=
  decide (G.tail d ∉ r :: p.map G.head ∧ G.tail d ≠ a.val)

def book (p : List E) (X : Tree) (dep : V → Nat) (a : Head) (s : Nat) :
    SpineBook G r where
  base := X
  rank := fun i => dep i.val
  thresh := fun _ g => if G.tail g.val = r then none else some (profile G r p dep a s s (G.tail g.val))

omit [DecidableEq E] in
theorem book_model (p : List E) (X U : Tree) (dep : V → Nat) (a : Head) (s t : Nat)
    (i : Deck) (aa : a.val ∉ p.map G.head)
    (agree : ∀ j ∈ spine G r p, X j = U j) :
    IsModel ((book G r p X dep a s).edition (tagLeft G r a) (tagRest G r p a) t i)
      U (spine G r p) (deckLevel G r p dep a s t i) := by
  refine ⟨?_,?_,?_⟩
  · cases i <;> exact agree
  · intro j jm
    have m := List.mem_cons_of_mem r ((spine_mem G r _ _).mp jm)
    cases i <;> exact (profile_on G r _ _ _ _ m).symm
  · intro j jm g
    by_cases u : G.tail g.val = a.val
    · have z : a.val ∉ r :: p.map G.head := by simp only [List.mem_cons, a.property,aa,or_self,not_false_eq_true]
      cases i <;> simp [-List.mem_cons,-List.mem_map,z,SpineBook.edition,SpineBook.raised,book,tagLeft,tagRest,u,
        a.property,deckLevel,profile,aa]
    by_cases v : G.tail g.val ∈ r :: p.map G.head
    · have empty : tagRest G r p a g.val = false := decide_eq_false (fun h => h.1 v)
      cases i <;> simp [-List.mem_cons,-List.mem_map,SpineBook.edition,SpineBook.raised,book,tagLeft,empty,u,v,
        deckLevel,profile]
    have w : G.tail g.val ≠ r := fun eq => v (List.mem_cons.mpr (Or.inl eq))
    have full : tagRest G r p a g.val = true := decide_eq_true ⟨v,u⟩
    cases i <;> simp [-List.mem_cons,-List.mem_map,SpineBook.edition,SpineBook.raised,book,tagLeft,full,u,v,w,
        deckLevel,profile]

omit [DecidableEq E] in
theorem book_allowed (p : List E) (X q : Tree) (dep : V → Nat) (a : Head) (s : Nat)
    {z : V} (w : Walk G r z p) (sel : Extends G r q p)
    (ns : NoShortcut G r q (spine G r p) (profile G r p dep a s s))
    (m : E → Bool) (out : ∀ g, m g = true → G.tail g ∉ r :: p.map G.head) :
    (book G r p X dep a s).Eligible (spine G r p) s m := by
  intro j jm g h
  have off := out g.val h
  have nr : G.tail g.val ≠ r := fun eq => off (List.mem_cons.mpr (Or.inl eq))
  have ne : g ≠ q j := fun eq => off (eq.symm ▸ tail_on_spine G r w q sel j jm)
  have bound := ns j jm g ne nr
  have hit := List.mem_cons_of_mem r ((spine_mem G r _ _).mp jm)
  rw [profile_on G r _ _ _ _ hit] at bound
  have eq : profile G r p dep a s s (G.tail g.val) = s := by
    simp only [profile,if_neg off,ite_self]
  rw [eq] at bound
  exact ⟨bound,by simp only [book,if_neg nr,eq]⟩

variable {vs : List V} {n : Nat} {p : List E} {x : {y : V // y ≠ r}}
variable {e f : {d : E // G.head d = x.val}} {Y X q : ParentMap G r}
namespace ThreeRows
variable (B : ThreeRows G r vs n p x e f Y X q)
include B

theorem list_decks {a b : Head} (T : TwoOutside G r p Y X q a b)
    (st : validDepth G r X B.cut.1 (G.tail (X a).val) ≤
      validDepth G r X B.cut.1 (G.tail (X b).val)) :
    ∃ out : List (Deck × Tree), out.Nodup ∧
      Adjacent (ProductMove Deck.Edge (Exchange G r)) out ∧
      (∀ i t, (i,t) ∈ out ↔ On G r X (spine G r p) t ∧
        Valid G r (graft (deckTree G r Y X q i) (spine G r p) t)) ∧
      ∃ d, out.head? = some (d,X) := by
  let dep := validDepth G r X B.cut.1
  let s := dep (G.tail (X a).val)
  let t := dep (G.tail (X b).val)
  let K := book G r p X dep a s
  let I := spine G r p
  have aa := (T.off a).mpr (Or.inl rfl)
  have sel := B.fixed _ B.cut.1 B.cut.2.1
  have frames := B.all_frames G r T
  have layers : ∀ d, Layer G r (deckTree G r Y X q d) I (deckLevel G r p dep a s t d) := by
    intro d
    cases d with
    | low => exact frames.1
    | mid => exact frames.2.1
    | high => exact frames.2.2
  have freeze : ∀ d, deckTree G r Y X q d x = f := by
    intro d
    cases d with
    | low => exact B.split.last
    | mid => exact B.cut.2.1
    | high => exact B.split.first
  have ns := B.no_shortcut G r q B.split.last _ frames.1
  have tags := book_allowed G r p X q dep a s B.term.1
    (B.fixed _ frames.1.valid B.split.last) ns
  have ok : K.Eligible I s (tagLeft G r a) := by
    apply tags
    intro d h
    have eq := of_decide_eq_true h
    rw [eq]
    simp [a.property,aa]
  have ok' : K.Eligible I s (tagRest G r p a) := by
    apply tags
    intro d h
    exact (of_decide_eq_true h).1
  have dis : ∀ d, tagLeft G r a d = true → tagRest G r p a d ≠ true :=
    fun _ l b => (of_decide_eq_true b).2 (of_decide_eq_true l)
  have finite := labels_listed G r B.split.fail.reduced B.split.fail.bound
  obtain ⟨out,nd,ad,mem,hd⟩ := K.enum_three finite I (spine_sorted G r X B.cut.1 B.term.1 sel).1
    ok ok' st dis
  refine ⟨out,nd,ad,?_,hd⟩
  intro d z
  have lay := layers d
  have agre := fun j jm => selected_agrees G r sel (B.fixed _ lay.valid (freeze d)) j
    ((spine_mem G r j p).mp jm)
  have modl := book_model G r p X _ dep a s t d aa agre
  have iff' := model_iff _ _ _ _ lay (B.no_shortcut G r _ (freeze d) _ lay) modl z
  have eq : (K.edition (tagLeft G r a) (tagRest G r p a) t d).base = X := by
    cases d <;> rfl
  rw [mem,iff',eq]

end ThreeRows
end Knuth
#print axioms Knuth.ThreeRows.list_decks

