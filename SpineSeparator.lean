import RowWalkSplice
set_option autoImplicit false
namespace Knuth.Frontier
universe u
variable {A : Type u} {R : A → A → Prop} {s : Nat → A} {n b t j : Nat}
variable {x y z : A} {l p q : List A}

/-- The spine contains rows 0,...,n-1 and a separate target n.
    The last step, from n-1 to n, is *not* assumed to be an edge. -/
structure Spine (R : A → A → Prop) (s : Nat → A) (n : Nat) : Prop where
  inj : ∀ i k, i ≤ n → k ≤ n → s i = s k → i = k
  step : ∀ i, i+1 < n → R (s i) (s (i+1))

structure Trip (R : A → A → Prop) (x y : A) (l : List A) : Prop where
  start : l.head? = some x
  finish : l.getLast? = some y
  adj : Adjacent R l

theorem Trip.first (h : Trip R x y l) : x ∈ l :=
  List.mem_reverse.mp (List.mem_of_getLast? (by simpa using h.start))

theorem Trip.last (h : Trip R x y l) : y ∈ l := List.mem_of_getLast? h.finish

def Apart (p q : List A) : Prop := ∀ a ∈ p, a ∉ q

theorem Apart.symm (h : Apart p q) : Apart q p :=
  fun a ha hb => h a hb ha

theorem first_hit (l : List A) (P : A → Prop) (h : ∃ a ∈ l, P a) :
    ∃ u a v, l = u ++ a::v ∧ P a ∧ ∀ z ∈ u, ¬P z := by
  classical
  induction l with
  | nil => simp at h
  | cons c l ih =>
    by_cases hc : P c
    · exact ⟨[],c,l,rfl,hc,by simp⟩
    · obtain ⟨x,hx,hp⟩ := h
      have m : x ∈ l := (List.mem_cons.mp hx).resolve_left (fun e => hc (e ▸ hp))
      obtain ⟨u,a,v,e,ha,hu⟩ := ih ⟨x,m,hp⟩
      refine ⟨c::u,a,v,congrArg (List.cons c) e,ha,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with eq | hq
      · subst z; exact hc
      · exact hu _ hq

theorem last_hit (l : List A) (P : A → Prop) (h : ∃ a ∈ l, P a) :
    ∃ u a v, l = u ++ a::v ∧ P a ∧ ∀ z ∈ v, ¬P z := by
  obtain ⟨u,a,v,e,ha,hu⟩ := first_hit l.reverse P (by simpa)
  refine ⟨v.reverse,a,u.reverse,?_,ha,fun z hz => hu z (List.mem_reverse.mp hz)⟩
  simpa [List.reverse_append,List.append_assoc] using congrArg List.reverse e

theorem prefix_trip {r : List A} (h : Trip R x y (p ++ z::r)) :
    Trip R x z (p ++ [z]) := by
  refine ⟨?_,List.getLast?_concat,?_⟩
  · simpa [List.head?_append] using h.start
  · apply adjacent_prefix (p ++ [z]) r
    simpa [List.append_assoc] using h.adj

theorem suffix_trip {r : List A} (h : Trip R x y (p ++ z::r)) :
    Trip R z y (z::r) := by
  refine ⟨rfl,?_,(adjacent_append_parts p (z::r) h.adj).2.1⟩
  have ht := h.finish
  rw [List.getLast?_append] at ht
  cases e : (z::r).getLast? with
  | none => cases List.getLast?_eq_none_iff.mp e
  | some w => simpa [e] using ht

theorem redirect {r d : List A} {w : A} (h : Trip R x y (p ++ z::r))
    (h' : Trip R z w d) : Trip R x w (p ++ d) := by
  refine ⟨?_,by simp [List.getLast?_append,h'.finish],?_⟩
  · simpa [List.head?_append,h'.start] using h.start
  · have parts := adjacent_append_parts _ _ h.adj
    apply adjacent_append _ _ parts.1 h'.adj
    intro a b ha hb
    exact parts.2.2 a b ha (h'.start.symm.trans hb)

theorem spine_extend (h : Spine R s n) (p : List A) (a k : Nat)
    (ha : a ≤ k) (hk : k < n) (hp : Trip R x (s a) p) :
    ∃ out, Trip R x (s k) out ∧
      ∀ z ∈ out, z ∈ p ∨ ∃ i, a < i ∧ i ≤ k ∧ s i = z := by
  induction k with
  | zero =>
    have e : a = 0 := by omega
    subst a
    exact ⟨p,hp,fun _ hz => Or.inl hz⟩
  | succ k ih =>
    by_cases e : a = k+1
    · subst a
      exact ⟨p,hp,fun _ hz => Or.inl hz⟩
    obtain ⟨out,ht,hm⟩ := ih (by omega) (by omega)
    refine ⟨out ++ [s (k+1)],⟨by simp [List.head?_append,ht.start],List.getLast?_concat,?_⟩,?_⟩
    · refine adjacent_append _ _ ht.adj (by trivial) ?_
      intro u v hu hv
      have eu := Option.some.inj (ht.finish.symm.trans hu)
      have ev : s (k+1) = v := Option.some.inj hv
      subst u; subst v
      exact h.step k hk
    · intro z hz
      rcases List.mem_append.mp hz with m | m
      · rcases hm z m with a' | ⟨i,h₁,h₂,h₃⟩
        · exact Or.inl a'
        · exact Or.inr ⟨i,h₁,by omega,h₃⟩
      · exact Or.inr ⟨k+1,by omega,by omega,(List.mem_singleton.mp m).symm⟩

def Capped (s : Nat → A) (n t : Nat) (p : List A) : Prop :=
  ∀ i, t < i → i ≤ n → s i ∉ p

/-- A prefix of the avoiding path through the first index > t. -/
theorem bridge_prefix {k : Nat} (h : Spine R s n) (ht : t < k) (kn : k ≤ n)
    (walk : List A) (hw : Trip R (s 0) (s k) walk) (avoids : s t ∉ walk) :
    ∃ j d, t < j ∧ j ≤ n ∧ Trip R (s 0) (s j) d ∧
      ∀ i, t ≤ i → i ≤ n → s i ∈ d → i = j := by
  let P : A → Prop := fun x => ∃ i, t < i ∧ i ≤ n ∧ s i = x
  obtain ⟨u,_,v,e,⟨j,tj,jn,rfl⟩,hu⟩ := first_hit walk P
    ⟨s k,hw.last,k,ht,kn,rfl⟩
  subst walk
  refine ⟨j,u ++ [s j],tj,jn,prefix_trip hw,?_⟩
  intro i ti ni mi
  rcases List.mem_append.mp mi with m | m
  · have ne : i ≠ t := by
      intro ei
      subst i
      exact avoids (List.mem_append_left _ m)
    exact (hu _ m ⟨i,by omega,ni,rfl⟩).elim
  · exact h.inj i j ni jn (List.mem_singleton.mp m)

theorem bridge_after_last_touch
    (s : Nat → A) (j : Nat) (d : List A) (p q : List A)
    (hd : Trip R (s 0) (s j) d) (has : s 0 ∈ p ∨ s 0 ∈ q) :
    ∃ z tail, (z ∈ p ∨ z ∈ q) ∧ Trip R z (s j) (z::tail) ∧
      (∀ a ∈ z::tail, a ∈ d) ∧ Apart tail p ∧ Apart tail q := by
  obtain ⟨u,z,tail,eq,hz,hs⟩ := last_hit d (fun i => i ∈ p ∨ i ∈ q)
    ⟨s 0,hd.first,has⟩
  subst d
  exact ⟨z,tail,hz,suffix_trip hd,fun _ m => List.mem_append_right _ m,
    fun a m n => hs a m (Or.inl n),fun a m n => hs a m (Or.inr n)⟩

/-- A state with one path at t-1 and the other at t.  Only the spine
    vertices up to t can occur.  No covering assertion is necessary. -/
def PairAt (R : A → A → Prop) (s : Nat → A) (n t : Nat) (X Y : A) : Prop :=
  ∃ p q, Trip R X (s (t-1)) p ∧ Trip R Y (s t) q ∧
    p.Nodup ∧ q.Nodup ∧ Apart p q ∧ Capped s n t p ∧ Capped s n t q

theorem advance_aux (h : Spine R s n) (ht : 0 < t) (tj : t < j) (jn : j ≤ n)
    (a b : Nat) (alt : (a = t-1 ∧ b = t) ∨ (a = t ∧ b = t-1))
    (hp : Trip R x (s a) p) (hq : Trip R y (s b) q)
    (pn : p.Nodup) (pq : Apart p q) (cp : Capped s n t p) (cq : Capped s n t q)
    (z : A) (w : List A) (zp : z ∈ p)
    (leg : Trip R z (s j) (z::w))
    (fresh : ∀ i, t ≤ i → i ≤ n → s i ∈ z::w → i = j)
    (off : Apart w q) :
    PairAt R s n j y x := by
  obtain ⟨pre,post,pe⟩ := split_point z p zp
  subst p
  have before : ∀ i, t ≤ i → i ≤ n → s i ∉ pre := by
    intro i ti ni mi
    have mem : s i ∈ pre ++ z::post := List.mem_append_left _ mi
    by_cases it : i = t
    · subst i
      rcases alt with ⟨_,eb⟩ | ⟨ea,_⟩
      · subst b; exact pq _ mem hq.last
      · subst a
        have suffix := suffix_trip hp
        exact (List.pairwise_append.mp pn).2.2 _ mi _ suffix.last rfl
    · exact cp i (by omega) ni mem
  have up := redirect hp leg
  have ab : t-1 ≤ b ∧ b ≤ t := by omega
  obtain ⟨back,bh,bm⟩ := spine_extend h q b (j-1) (by omega) (by omega) hq
  have apart : Apart (pre ++ z::w) back := by
    intro u mu bu
    rcases bm u bu with qmem | ⟨i,bi,ij,e⟩
    · rcases List.mem_append.mp mu with pm | wm
      · exact pq _ (List.mem_append_left _ pm) qmem
      · rcases List.mem_cons.mp wm with he | hm
        · subst u; exact pq z (List.mem_append_right _ List.mem_cons_self) qmem
        · exact off u hm qmem
    · subst u
      rcases List.mem_append.mp mu with pm | wm
      · exact before i (by omega) (by omega) pm
      · have := fresh i (by omega) (by omega) wm
        omega
  obtain ⟨u,uh,uf,ua,un,um⟩ := simple_subwalk R _ _ _ up.start up.finish up.adj
  obtain ⟨v,vh,vf,va,vn,vm⟩ := simple_subwalk R _ _ _ bh.start bh.finish bh.adj
  refine ⟨v,u,⟨vh,vf,va⟩,⟨uh,uf,ua⟩,vn,un,
    fun w wv wu => apart w (um w wu) (vm w wv),?_,?_⟩
  · intro i ji ni mi
    rcases bm _ (vm _ mi) with mq | ⟨k,_,kj,e⟩
    · exact cq i (by omega) ni mq
    · have := h.inj k i (by omega) ni e
      omega
  · intro i ji ni mi
    rcases List.mem_append.mp (um _ mi) with mp | mw
    · exact before _ (by omega) ni mp
    · have := fresh i (by omega) ni mw
      omega

theorem advance {k : Nat} (h : Spine R s n) (ht : 0 < t) (tk : t < k) (kn : k ≤ n)
    (state : PairAt R s n t x y) (zero : x = s 0 ∨ y = s 0)
    (avoiding : ∃ l, Trip R (s 0) (s k) l ∧ s t ∉ l) :
    ∃ j, t < j ∧ j ≤ n ∧ (PairAt R s n j x y ∨ PairAt R s n j y x) := by
  obtain ⟨p,q,hp,hq,pn,qn,pq,cp,cq⟩ := state
  obtain ⟨walk,hw,avoids⟩ := avoiding
  obtain ⟨j,d,tj,jn,leg,guard⟩ := bridge_prefix h tk kn walk hw avoids
  have has : s 0 ∈ p ∨ s 0 ∈ q := by
    rcases zero with e | e
    · exact Or.inl (e ▸ hp.first)
    · exact Or.inr (e ▸ hq.first)
  obtain ⟨z,tail,zmem,zt,sub,ap,aq⟩ := bridge_after_last_touch s j d p q leg has
  have fresh := fun i ti ni m => guard i ti ni (sub _ m)
  refine ⟨j,tj,jn,?_⟩
  rcases zmem with pz | qz
  · exact Or.inr (advance_aux h ht tj jn (t-1) t (Or.inl ⟨rfl,rfl⟩)
      hp hq pn pq cp cq z tail pz zt fresh aq)
  · exact Or.inl (advance_aux h ht tj jn t (t-1) (Or.inr ⟨rfl,rfl⟩)
      hq hp qn pq.symm cq cp z tail qz zt fresh ap)

theorem initial (h : Spine R s n) (hb : 0 < b) (bn : b < n) :
    PairAt R s n b (s 0) (s b) := by
  obtain ⟨p,hp,hm⟩ := spine_extend h [s 0] 0 (b-1) (by omega) (by omega)
    (x := s 0) ⟨rfl,rfl,by trivial⟩
  obtain ⟨u,uh,uf,ua,un,um⟩ := simple_subwalk R _ _ _ hp.start hp.finish hp.adj
  have guard : ∀ i, b ≤ i → i ≤ n → s i ∉ u := by
    intro i ib ni m
    rcases hm _ (um _ m) with e | ⟨k,_,kb,ek⟩
    · have := h.inj i 0 ni (by omega) (List.mem_singleton.mp e)
      omega
    · have := h.inj k i (by omega) ni ek
      omega
  refine ⟨u,[s b],⟨uh,uf,ua⟩,⟨rfl,rfl,by trivial⟩,un,by simp,?_,
    fun i bi ni => guard i (by omega) ni,?_⟩
  · intro x hx e
    have eq := List.mem_singleton.mp e
    subst x; exact guard b (by omega) (by omega) hx
  · intro i bi ni m
    have := h.inj i b ni (by omega) (List.mem_singleton.mp m)
    omega

/-- Direct two-path selection for the segment splice, with arbitrary pairing
    and zero-length paths allowed. This is a constructive spine-specific
    replacement for the set form of Menger's theorem. -/
theorem two_paths_or_separator_all (h : Spine R s n) (hb : 0 < b) (bn : b < n) :
    (PairAt R s n n (s 0) (s b) ∨ PairAt R s n n (s b) (s 0)) ∨
    ∃ t, b ≤ t ∧ t < n ∧ ∀ j, t < j → j ≤ n → ∀ l, Trip R (s 0) (s j) l → s t ∈ l := by
  classical
  let P := fun k => ∃ t, k + t = n ∧ b ≤ t ∧
    (PairAt R s n t (s 0) (s b) ∨ PairAt R s n t (s b) (s 0))
  obtain ⟨k,⟨t,kt,bt,state⟩,min⟩ := least_nat_witness P (n-b)
    ⟨b,by omega,by omega,Or.inl (initial h hb bn)⟩
  by_cases tn : t = n
  · subst t; exact Or.inl state
  refine Or.inr ⟨t,bt,by omega,?_⟩
  intro i ti in' l leg
  apply Classical.byContradiction
  intro avoids
  have more : ∃ j, t < j ∧ j ≤ n ∧
      (PairAt R s n j (s 0) (s b) ∨ PairAt R s n j (s b) (s 0)) := by
    rcases state with a | a
    · exact advance h (by omega) ti in' a (Or.inl rfl) ⟨l,leg,avoids⟩
    · obtain ⟨j,tj,jn,next⟩ := advance h (by omega) ti in' a (Or.inr rfl) ⟨l,leg,avoids⟩
      exact ⟨j,tj,jn,next.symm⟩
  obtain ⟨j,tj,jn,next⟩ := more
  have := min (n-j) ⟨j,by omega,by omega,next⟩
  omega

theorem two_paths_or_separator (h : Spine R s n) (hb : 0 < b) (bn : b < n) :
    (PairAt R s n n (s 0) (s b) ∨ PairAt R s n n (s b) (s 0)) ∨
    ∃ t, b ≤ t ∧ t < n ∧ ∀ l, Trip R (s 0) (s n) l → s t ∈ l := by
  rcases two_paths_or_separator_all h hb bn with win | ⟨u,bu,un,all⟩
  · exact Or.inl win
  · exact Or.inr ⟨u,bu,un,all n un (Nat.le_refl n)⟩

#print axioms two_paths_or_separator
#print axioms two_paths_or_separator_all
end Knuth.Frontier

