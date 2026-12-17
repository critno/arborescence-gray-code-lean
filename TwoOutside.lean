import ThreeRows
set_option autoImplicit false
namespace Knuth
variable {V E : Type} (G : Digraph V E) (r : V) [DecidableEq V] [DecidableEq E]
local notation "Tree" => ParentMap G r
local notation "Head" => {y : V // y ≠ r}


omit [DecidableEq V] [DecidableEq E] in
theorem avoid_path_heads (a : Tree) (h : Head) {m : V} {p : List E}
    (w : Walk G r m p) (sel : Extends G r a p)
    (off : h.val ∉ p.map G.head) {v : V} (hv : v ∈ r :: p.map G.head) :
    Avoid G r a h v := by
  rcases List.mem_cons.mp hv with eq | hv
  · subst v
    exact .root
  obtain ⟨d,l,t,eq,hd,wl,_⟩ := split_walk_at_head G w v hv
  have sub : ∀ e ∈ l ++ [d], e ∈ p := by
    intro e he
    rw [eq]
    rcases List.mem_append.mp he with lm | em
    · exact List.mem_append_left _ lm
    · obtain rfl := List.mem_singleton.mp em
      exact List.mem_append_right _ List.mem_cons_self
  have wv : Walk G r v (l ++ [d]) := by
    have step : Walk G (G.tail d) (G.head d) [d] := .cons _ (.nil _)
    exact hd ▸ walk_append G wl step
  exact avoid_along_walk G r a h wv .root (fun e he => sel e (sub e he))
    (fun e he eh => off (List.mem_map.mpr ⟨e,sub e he,eh⟩))

/-- A labelled one-head change. -/
structure FlipAt (a b : Tree) (i : Head) : Prop where
  diff : a i ≠ b i
  same : ∀ j, j ≠ i → a j = b j

omit [DecidableEq V] [DecidableEq E] in
theorem flip_at_exists (a b : Tree) (ex : Exchange G r a b) :
    ∃ i, FlipAt G r a b i := by
  obtain ⟨i,ne,eq⟩ := ex
  exact ⟨i,fun h => ne (congrArg Subtype.val h),fun j hj => Subtype.ext (eq j hj)⟩

structure TwoOutside (p : List E) (Y X q : Tree) (a b : Head) : Prop where
  ab : a ≠ b
  off : ∀ h : Head, h.val ∉ p.map G.head ↔ h = a ∨ h = b
  left : FlipAt G r X Y a
  right : FlipAt G r X q b

variable {vs : List V} {n : Nat} {p : List E} {x : {y : V // y ≠ r}}
variable {e f : {d : E // G.head d = x.val}} {Y X q : ParentMap G r}
namespace ThreeRows
variable (B : ThreeRows G r vs n p x e f Y X q)
include B


omit [DecidableEq E] in
theorem row (t : Tree) (v : Valid G r t) (tf : t x = f) :
    t = Y ∨ t = X ∨ t = q := by
  have m := B.split.contains G r t v tf
  simpa using m

omit [DecidableEq E] in
theorem inadmissible_pair (a b : Head) (ab : a ≠ b) (la : FlipAt G r X Y a)
    (lb : FlipAt G r X q b) (t : Tree) (tf : t x = f)
    (ta : t a = Y a) (tb : t b = q b) : ¬Valid G r t := by
  intro v
  rcases B.row G r t v tf with e0|e0|e0
  · subst t
    exact lb.diff ((la.same b (Ne.symm ab)).trans tb)
  · subst t
    exact la.diff ta
  · subst t
    exact la.diff ((lb.same a ab).trans ta)

theorem two_outside : ∃ a b, TwoOutside G r p Y X q a b := by
  have adj := B.split.order.2.2
  obtain ⟨a,la⟩ := flip_at_exists G r X Y (exchange_symm G r adj.1)
  obtain ⟨b,lb⟩ := flip_at_exists G r X q adj.2.1
  have yv := B.split.valid_first G r
  have qv := B.split.valid_last G r
  have xv := B.cut.1
  have xf := B.cut.2.1
  have py := B.split.path
  have pq := B.fixed q qv B.split.last
  have px := B.fixed X xv xf
  have ab : a ≠ b := by
    intro eq
    subst b
    have edge : Exchange G r Y q := by
      have ne : (Y a).val ≠ (q a).val := by
        intro eq
        apply B.split.endpoints_distinct G r
        funext h
        by_cases e0 : h = a
        · subst h; exact Subtype.ext eq.symm
        exact (lb.same h e0).symm.trans (la.same h e0)
      exact ⟨a,ne,fun h he => congrArg Subtype.val ((la.same h he).symm.trans (lb.same h he))⟩
    apply B.cut.2.2.2.2
    refine ⟨[Y,q],rfl,rfl,⟨edge,trivial⟩,?_⟩
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with he|he
    · subst t; exact ⟨yv,B.split.first,Ne.symm B.cut.2.2.1⟩
    · subst t; exact ⟨qv,B.split.last,B.cut.2.2.2.1⟩
  refine ⟨a,b,ab,?_,la,lb⟩
  intro h
  constructor
  · intro off
    obtain ⟨w,_,ne⟩ := B.split.fail.reduced.mobile h (X h)
    obtain ⟨t,v,s,hw⟩ := outside_label_usable G r B.split.fail.reduced B.term.1 X xv px h off (w h)
    have tf := B.split.any_path G r t s
    have hx : X h ≠ t h := fun e0 => ne (hw.symm.trans e0.symm)
    rcases B.row G r t v tf with eq | eq | eq
    · subst t
      exact Or.inl (Classical.byContradiction fun hn => hx (la.same h hn))
    · subst t; exact False.elim (hx rfl)
    · subst t
      exact Or.inr (Classical.byContradiction fun hn => hx (lb.same h hn))
  · intro hs hm
    rcases hs with eq | eq
    · subst h; exact la.diff (selected_agrees G r px py a hm)
    · subst h; exact lb.diff (selected_agrees G r px pq b hm)

theorem outer_sources {a b : Head} (T : TwoOutside G r p Y X q a b) :
    G.tail (Y a).val = b.val ∧ G.tail (q b).val = a.val := by
  have yv := B.split.valid_first G r
  have qv := B.split.valid_last G r
  have py := B.split.path
  have pq := B.fixed q qv B.split.last
  have xa : x ≠ a := by
    intro eq
    have hx := root_inside G r B.split.fail x e B.split.root
    exact (T.off a).mpr (Or.inl rfl) (eq ▸ hx)
  have xb : x ≠ b := by
    intro eq
    have hx := root_inside G r B.split.fail x e B.split.root
    exact (T.off b).mpr (Or.inr rfl) (eq ▸ hx)
  have outside : ∀ v : V, v ∉ r :: p.map G.head → v = a.val ∨ v = b.val := by
    intro v ov
    have nr : v ≠ r := fun h => ov (List.mem_cons.mpr (Or.inl h))
    have no : v ∉ p.map G.head := fun h => ov (List.mem_cons_of_mem _ h)
    exact ((T.off ⟨v,nr⟩).mp no).imp (congrArg Subtype.val) (congrArg Subtype.val)
  constructor
  · have no : G.tail (Y a).val ∉ r :: p.map G.head := by
      intro pm
      have av := avoid_path_heads G r q a B.term.1 pq ((T.off a).mpr (Or.inl rfl)) pm
      exact B.inadmissible_pair G r a b T.ab T.left T.right (replace G r q a (Y a))
        ((replace_away G r q a _ x xa).trans B.split.last) (replace_at G r q a _)
        (replace_away G r q a _ b (Ne.symm T.ab)) (valid_replace_of_avoid G r q a _ qv av)
    exact (outside _ no).resolve_left (no_chosen_loop G r Y yv a)
  · have no : G.tail (q b).val ∉ r :: p.map G.head := by
      intro pm
      have av := avoid_path_heads G r Y b B.term.1 py ((T.off b).mpr (Or.inr rfl)) pm
      exact B.inadmissible_pair G r a b T.ab T.left T.right (replace G r Y b (q b))
        ((replace_away G r Y b _ x xb).trans B.split.first) (replace_away G r Y b _ a T.ab)
        (replace_at G r Y b _) (valid_replace_of_avoid G r Y b _ yv av)
    exact (outside _ no).resolve_right (no_chosen_loop G r q qv b)

theorem outer_defaults {a b : Head} (T : TwoOutside G r p Y X q a b) :
    (G.tail (X a).val ∈ r :: p.map G.head ∧ G.tail (X a).val ≠ x.val) ∧
    (G.tail (X b).val ∈ r :: p.map G.head ∧ G.tail (X b).val ≠ x.val) := by
  have yx := B.outer_sources G r T
  have vx := B.cut.1
  have sx := B.fixed X vx B.cut.2.1
  have leaf := terminal_neighbour_leaf G r X X vx vx (Or.inl rfl) x B.term sx
  have inside : ∀ v : V, v ≠ a.val → v ≠ b.val → v ∈ r :: p.map G.head := by
    intro v va vb
    by_cases eq : v = r
    · exact List.mem_cons.mpr (Or.inl eq)
    apply List.mem_cons_of_mem
    apply Classical.byContradiction
    intro off
    rcases (T.off ⟨v,eq⟩).mp off with e0|e0
    · exact va (congrArg Subtype.val e0)
    · exact vb (congrArg Subtype.val e0)
  exact ⟨⟨inside _ (no_chosen_loop G r X vx a)
    (fun h => T.left.diff (B.split.fail.reduced.simple a _ _ (h.trans yx.1.symm))),leaf a⟩,
    ⟨inside _ (fun h => T.right.diff (B.split.fail.reduced.simple b _ _ (h.trans yx.2.symm)))
      (no_chosen_loop G r X vx b),leaf b⟩⟩

theorem outer_binary {a b : Head} (T : TwoOutside G r p Y X q a b) :
    (∀ g : {d : E // G.head d = a.val}, g = X a ∨ g = Y a) ∧
    (∀ g : {d : E // G.head d = b.val}, g = X b ∨ g = q b) := by
  have every : ∀ i : Head, i.val ∉ p.map G.head →
      ∀ g : {d : E // G.head d = i.val}, g = Y i ∨ g = X i ∨ g = q i := by
    intro i no g
    obtain ⟨t,v,s,hi⟩ := outside_label_usable G r B.split.fail.reduced B.term.1
      Y (B.split.valid_first G r) B.split.path i no g
    have tf := B.split.any_path G r t s
    rw [← hi]
    rcases B.row G r t v tf with eq|eq|eq <;> subst t <;> simp
  constructor
  · intro g
    rcases every a ((T.off a).mpr (Or.inl rfl)) g with e0|e0|e0
    · exact Or.inr e0
    · exact Or.inl e0
    · exact Or.inl (e0.trans (T.right.same a T.ab).symm)
  · intro g
    rcases every b ((T.off b).mpr (Or.inr rfl)) g with e0|e0|e0
    · exact Or.inl (e0.trans (T.left.same b (Ne.symm T.ab)).symm)
    · exact Or.inl e0
    · exact Or.inr e0

end ThreeRows
end Knuth
#print axioms Knuth.ThreeRows.two_outside
#print axioms Knuth.ThreeRows.outer_sources
#print axioms Knuth.ThreeRows.outer_defaults
#print axioms Knuth.ThreeRows.outer_binary

