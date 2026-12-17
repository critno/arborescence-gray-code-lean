import TerminalPlan
set_option autoImplicit false
namespace Knuth.Twins
open Frontier
universe u
variable {A : Type u} {R : A → A → Prop} {r : A → Bool}
variable {Q D : List A} {a l c d s : List (Bool × A)} {i j k m w z h t x y : Bool × A}

theorem outside_join_five (aa : Trip (SegmentMove r R) i j a)
    (ll : Trip (SegmentMove r R) k m l) (cc : Trip (SegmentMove r R) w z c)
    (dd : Trip (SegmentMove r R) h t d) (ss : Trip (SegmentMove r R) x y s)
    (ab : SegmentMove r R j k) (bc : SegmentMove r R m w) (cd : SegmentMove r R z h)
    (ds : SegmentMove r R t x)
    (n : (a ++ c ++ s).Nodup)
    (mem : ∀ q, q ∈ a ++ c ++ s ↔ q.2 ∈ Q ∧ q.2 ∉ D ∧ (q.1 = true → r q.2 = true))
    (sub : ∀ y ∈ D, y ∈ Q ∧ r y = true) (pair : PairCover D l d) :
    Spliced R r Q i y := by
  have dis : Apart (a ++ c ++ s) (l ++ d) := fun u ha hb => ((mem _).mp ha).2.1 ((pair.2 _).mp hb)
  have old := List.pairwise_append.mp n
  have reorder : ∀ q, q ∈ a ++ l ++ c ++ d ↔ q ∈ a ++ c ∨ q ∈ l ++ d := by
    intro q;simp only [List.mem_append,or_assoc,or_comm,or_left_comm]
  refine ⟨_,trip_append (trip_append (trip_append (trip_append aa ll ab) cc bc) dd cd) ss ds,
    ?_,?_⟩
  · rw [List.Nodup,List.pairwise_append]
    refine ⟨four_nodup old.1 pair.1 (fun u hu => dis _ (List.mem_append_left _ hu)),old.2.1,?_⟩
    intro u hu v hv e;subst v
    exact ((reorder _).mp hu).elim (fun h => old.2.2 _ h _ hv rfl)
      (fun h => dis _ (List.mem_append_right _ hv) h)
  intro q
  rw [List.mem_append,reorder,or_right_comm,← List.mem_append,mem,pair.2]
  constructor
  · rintro (⟨qm,_,qv⟩ | m)
    · exact ⟨qm,qv⟩
    · exact ⟨(sub _ m).1,fun _ => (sub _ m).2⟩
  · intro p
    by_cases u : q.2 ∈ D
    · exact Or.inr u
    · exact Or.inl ⟨p.1,u,p.2⟩

theorem fill_chord [DecidableEq A]
    (R : A → A → Prop) (sym : ∀ x y, R x y → R y x) (r : A → Bool)
    (Q D : List A) (F M U V : A)
    (hd : D.head? = some F) (tl : D.getLast? = some M)
    (sub : ∀ y ∈ D, y ∈ Q ∧ r y = true) (ad : Adjacent R D) (nd : D.Nodup)
    (u : U ∈ D) (v : V ∈ D)
    (aa : Trip (SegmentMove r R) i j a)
    (cc : Trip (SegmentMove r R) w z c)
    (ss : Trip (SegmentMove r R) x y s)
    (n : (a ++ c ++ s).Nodup)
    (mem : ∀ q, q ∈ a ++ c ++ s ↔ q.2 ∈ Q ∧ q.2 ∉ D ∧ (q.1 = true → r q.2 = true))
    (left : ∀ t, SegmentMove r R j (t,F))
    (right : ∀ t, SegmentMove r R (t,M) w)
    (zu : R z.2 U) (xv : R x.2 V) :
    Spliced R r Q i y := by
  have ab : SegmentMove r R z (z.1,U) := Or.inr ⟨zu,fun _ _ => rfl⟩
  have ba : SegmentMove r R (x.1,V) x := Or.inr ⟨sym _ _ xv,fun _ _ => rfl⟩
  by_cases eq : x.1 = z.1
  · obtain ⟨p,q,t,k,ap,dq,pair⟩ := regular_lanes R sym r D F M U V hd tl
      (fun _ m => (sub _ m).2) ad nd u v z.1
    rw [eq] at ba
    exact outside_join_five aa ap cc dq ss (left t) (right k) ab ba n mem sub pair
  · obtain ⟨p,q,t,k,ap,dq,pair⟩ := switch_lanes R sym r D F M U V hd tl
      (fun _ m => (sub _ m).2) ad nd u v z.1
    rw [Bool.eq_not_of_ne eq] at ba
    have pc := ((List.reverse_perm c).append_left a).append_right s
    exact outside_join_five aa ap (reverse_trip (seg_symm r sym) cc) dq ss (left t)
      (seg_symm r sym _ _ ab) (seg_symm r sym _ _ (right k)) ba (pc.nodup_iff.mpr n)
      (fun q => pc.mem_iff.trans (mem q)) sub pair

theorem substitute_edge {p q f g : List A} {a b e d t u : A}
    (old : Trip R a b (p ++ [e,d] ++ q)) (left : Trip R e t f) (right : Trip R u d g) :
    Trip R a t (p ++ f) ∧ Trip R u b (g ++ q) := by
  have op : Adjacent R (p ++ [e,d] ++ q) := old.adj
  have adj := adjacent_append_parts (p ++ [e,d]) q op
  have adj' := adjacent_append_parts p [e,d] adj.1
  refine ⟨⟨?_,by simp [List.getLast?_append,left.finish],?_⟩,
    ⟨by simp [List.head?_append,right.start],?_,?_⟩⟩
  · simpa [List.head?_append,left.start] using old.start
  · refine adjacent_append _ _ adj'.1 left.adj ?_
    intro x y hx hy
    exact adj'.2.2 _ _ hx (by rw [← hy,left.start];rfl)
  · have eq := old.finish
    rw [List.getLast?_append,List.getLast?_append,show [e,d].getLast? = some d from rfl] at eq
    rw [List.getLast?_append,right.finish];exact eq
  · refine adjacent_append _ _ right.adj adj.2.1 ?_
    intro x y hx hy
    exact adj.2.2 _ _ (by rw [← hx,right.finish,List.getLast?_append];rfl) hy

theorem replace_pair {L B : List A} {e d : A} {p q f g s : List A}
    (eq : L = p ++ [e,d] ++ q) (bc : B = f ++ g)
    (nd : (L ++ s).Nodup) (nr : B.Nodup)
    (shared : ∀ z ∈ L ++ s, z ∈ B → z = e ∨ z = d) (me : e ∈ B) (md : d ∈ B) :
    ((p ++ f) ++ (g ++ q) ++ s).Nodup ∧
    ∀ z, z ∈ (p ++ f) ++ (g ++ q) ++ s ↔ z ∈ L ++ s ∨ z ∈ B := by
  subst L;subst B
  have old : (p ++ ([e,d] ++ (q ++ s))).Nodup := by simpa only [List.append_assoc] using nd
  have outer := List.pairwise_append.mp old
  have inner := List.pairwise_append.mp outer.2.1
  have small : ∀ z ∈ p ++ (q ++ s), z ∈ (p ++ [e,d] ++ q) ++ s ∧ z ≠ e ∧ z ≠ d := by
    intro z h
    rcases List.mem_append.mp h with m | m
    · exact ⟨List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ m)),
        outer.2.2 _ m e (List.mem_append_left _ (by simp)),
        outer.2.2 _ m d (List.mem_append_left _ (by simp))⟩
    · refine ⟨?_,Ne.symm (inner.2.2 e (by simp) _ m),Ne.symm (inner.2.2 d (by simp) _ m)⟩
      rw [List.append_assoc];exact List.mem_append_right _ m
  have dis : Apart (p ++ (q ++ s)) (f ++ g) := by
    intro z h k
    exact (shared _ (small _ h).1 k).elim (small _ h).2.1 (small _ h).2.2
  constructor
  · suffices (p ++ ((f ++ g) ++ (q ++ s))).Nodup by simpa only [List.append_assoc] using this
    rw [List.Nodup,List.pairwise_append,List.pairwise_append]
    refine ⟨outer.1,⟨nr,inner.2.1,?_⟩,?_⟩
    · intro x hx y hy e;subst y
      exact dis x (List.mem_append_right _ hy) hx
    · intro x hx y hy e;subst y
      rcases List.mem_append.mp hy with a | b
      · exact dis _ (List.mem_append_left _ hx) a
      · exact outer.2.2 _ hx _ (List.mem_append_right _ b) rfl
  · intro z
    have prior : z ∈ p ++ [e,d] ++ q ++ s ↔ z ∈ p ++ (q ++ s) ∨ z = e ∨ z = d := by
      simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,false_or,or_comm,or_left_comm,or_assoc]
    have after : z ∈ p ++ f ++ (g ++ q) ++ s ↔ z ∈ p ++ (q ++ s) ∨ z ∈ f ++ g := by
      simp only [List.mem_append,or_comm,or_left_comm,or_assoc]
    rw [prior,after]
    exact ⟨fun h => h.imp Or.inl id,fun h => h.elim
      (fun k => k.imp id (fun j => j.elim (fun e => e.symm ▸ me) (fun e => e.symm ▸ md))) Or.inr⟩

def GapDetour (R : A → A → Prop) (r : A → Bool)
    (Q D : List A) (T F M : A) (arms : List (Bool × A)) : Prop :=
  ∀ b : Bool, ∃ p q j k,
    Trip (SegmentMove r R) (b,T) j p ∧ Trip (SegmentMove r R) k (!b,T) q ∧
    (∀ i, SegmentMove r R j (i,F)) ∧ (∀ i, SegmentMove r R (i,M) k) ∧
    (p ++ q).Nodup ∧
    (∀ z ∈ arms, z ∈ p ++ q → z.2 = T) ∧
    (∀ z, z ∈ arms ∨ z ∈ p ++ q ↔ z.2 ∈ Q ∧ z.2 ∉ D ∧ (z.1 = true → r z.2 = true))

theorem GapDetour.relabel {B C : List (Bool × A)} {T F M : A}
    (g : GapDetour R r Q D T F M B) (m : ∀ z, z ∈ B ↔ z ∈ C) :
    GapDetour R r Q D T F M C := by
  intro b
  obtain ⟨p,q,j,k,a,c,l,d,n,x,y⟩ := g b
  exact ⟨p,q,j,k,a,c,l,d,n,fun z h => x _ ((m _).mpr h),fun z => by rw [← m,y]⟩

theorem splice_exposed [DecidableEq A]
    (R : A → A → Prop) (sym : ∀ x y, R x y → R y x) (r : A → Bool)
    (Q D : List A) (T F M U V : A)
    (hd : D.head? = some F) (tl : D.getLast? = some M)
    (sub : ∀ y ∈ D, y ∈ Q ∧ r y = true) (ad : Adjacent R D) (nd : D.Nodup)
    (u : U ∈ D) (v : V ∈ D)
    (ap : Trip (SegmentMove r R) i z a)
    (sp : Trip (SegmentMove r R) y x s)
    (n : (a ++ s).Nodup)
    (zu : R z.2 U) (xv : R x.2 V)
    (ex : Exposes T a)
    (det : GapDetour R r Q D T F M (a ++ s)) :
    Spliced R r Q i y := by
  obtain ⟨l,d,b,eq⟩ := ex
  obtain ⟨p,q,j,k,pa,qa,link,link',pn,pt,pm⟩ := det b
  have both : ∀ t ∈ a ++ s, t ∈ p ++ q → t = (b,T) ∨ t = (!b,T) := by
    intro t m m'
    have e := pt _ m m'
    exact if z : t.1 = b then Or.inl (Prod.ext z e)
      else Or.inr (Prod.ext (Bool.eq_not_of_ne z) e)
  obtain ⟨nr,mr⟩ := replace_pair eq rfl n pn both
    (List.mem_append_left _ pa.first) (List.mem_append_right _ qa.last)
  have orig : Trip (SegmentMove r R) i z (l ++ [(b,T),(!b,T)] ++ d) := eq ▸ ap
  obtain ⟨u₁,u₂⟩ := substitute_edge orig pa qa
  have perm := (List.reverse_perm s).append_left ((l ++ p) ++ (q ++ d))
  exact fill_chord R sym r Q D F M U V hd tl sub ad nd u v
    u₁ u₂ (reverse_trip (seg_symm r sym) sp) (perm.nodup_iff.mpr nr)
    (fun t => perm.mem_iff.trans ((mr t).trans (pm t))) link link' zu xv

theorem splice_chord [DecidableEq A]
    (R : A → A → Prop) (sym : ∀ x y, R x y → R y x) (r : A → Bool)
    (Q D : List A) (T F M U V : A)
    (hd : D.head? = some F) (tl : D.getLast? = some M)
    (sub : ∀ y ∈ D, y ∈ Q ∧ r y = true) (ad : Adjacent R D) (nd : D.Nodup)
    (u : U ∈ D) (v : V ∈ D)
    (ap : Trip (SegmentMove r R) i z a)
    (sp : Trip (SegmentMove r R) y x s)
    (n : (a ++ s).Nodup)
    (zu : R z.2 U) (xv : R x.2 V)
    (ex : Exposes T a ∨ Exposes T s)
    (det : GapDetour R r Q D T F M (a ++ s)) :
    Spliced R r Q i y := by
  rcases ex with h | h
  · exact splice_exposed R sym r Q D T F M U V hd tl sub ad nd u v ap sp n zu xv h det
  · have perm : (a ++ s).Perm (s ++ a) := List.perm_append_comm
    exact Spliced.rev sym (splice_exposed R sym r Q D T F M V U hd tl sub ad nd v u sp ap
      (perm.nodup_iff.mp n) xv zu h (det.relabel (fun _ => perm.mem_iff)))
#print axioms splice_chord
end Knuth.Twins

