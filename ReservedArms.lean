import OuterDetour
set_option autoImplicit false
namespace Knuth.Twins
open Frontier
universe u
variable {A : Type u}

def OuterSlots [DecidableEq A] (p S : List A) : List A := p.filter (fun y => decide (y ∉ S))

theorem slots_mem [DecidableEq A] {p S : List A} {y : A} :
    y ∈ OuterSlots p S ↔ y ∈ p ∧ y ∉ S := by simp [OuterSlots]

/-- Split a simple path at its first excursion into a marked outer segment.
    The row anchors in S absorb all unoccupied intervals up to T; the two
    lifted arms occupy at most one interval in each other outer segment. -/
theorem anchored_arms [DecidableEq A]
    (R : A → A → Prop) (sym : ∀ x y, R x y → R y x) (r : A → Bool)
    (S p q : List A) (runs : List (Bool × List A)) (Y X P Q T : A)
    (sh : S.head? = some Y) (st : S.getLast? = some T)
    (sr : ∀ y ∈ S, r y = true) (sa : Adjacent R S) (sn : S.Nodup)
    (ext : Apart (runs.flatMap Prod.snd) S)
    (pp : Trip R Y P p) (qq : Trip R X Q q) (pn : p.Nodup) (qn : q.Nodup)
    (apart : Apart p q) (ur : ∀ y ∈ p ++ q, r y = true)
    (por : Portions p q runs) :
    ∃ l d i j f,
      Trip (SegmentMove r R) (true,Y) (i,P) l ∧ Trip (SegmentMove r R) (false,X) (j,Q) d ∧
      (l ++ d).Nodup ∧ (Exposes T l ∨ Exposes T d) ∧
      (∀ z, z ∈ l ++ d ↔ z.2 ∈ S ∨ (z.2 ∈ OuterSlots (p ++ q) S ∧ z.1 = f z.2)) ∧
      ∀ D, (true,D) ∈ runs → Occupation (OuterSlots (p ++ q) S) f D := by
  obtain ⟨m,mb⟩ := terminal_plan_exists sh (List.mem_append_left q pp.first) sa sn
  obtain ⟨f,af,fh⟩ := assign S p pn true
  obtain ⟨g,ag,gh⟩ := assign S q qn false
  obtain ⟨la,ln,lh,lt,lm⟩ := spread m f sym p (fun _ h => List.mem_append_left _ h) pp.adj af pn
  obtain ⟨da,dn,dh,dt,dm⟩ := spread m g sym q (fun _ h => List.mem_append_right _ h) qq.adj ag qn
  let l := p.flatMap (piece m f)
  let d := q.flatMap (piece m g)
  have lr : ∀ z, z ∈ l ++ d ↔ z.2 ∈ S ∨ (z.2 ∈ p ++ q ∧ z.1 = chooseTrack p f g z.2) := by
    intro z
    unfold l d
    rw [List.mem_append,lm,dm]
    exact covered_by_anchors m f g apart z
  have ok : ∀ z ∈ l ++ d, r z.2 = true := fun z h =>
    ((lr _).mp h).elim (sr _) (fun e => ur _ e.1)
  refine ⟨l,d,outgoing S P (f P),outgoing S Q (g Q),chooseTrack p f g,
    ⟨by rw [lh,pp.start];simp [fh Y pp.start],by rw [lt,pp.finish];rfl,
      seg_rows r _ la (fun z h => ok _ (List.mem_append_left _ h))⟩,
    ⟨by rw [dh,qq.start];simp [gh X qq.start],by rw [dt,qq.finish];rfl,
      seg_rows r _ da (fun z h => ok _ (List.mem_append_right _ h))⟩,?_,?_,?_,?_⟩
  · rw [List.Nodup,List.pairwise_append]
    refine ⟨ln,dn,?_⟩
    intro x hx y hy e;subst y
    exact apart _ ((lm _).mp hx).1 ((dm _).mp hy).1
  · obtain ⟨x,u,s,e⟩ := mb T st
    exact (List.mem_append.mp u).imp (fun h => expose_piece m f p T x h s e)
      (fun h => expose_piece m g q T x h s e)
  · intro z
    rw [lr,slots_mem]
    by_cases s : z.2 ∈ S <;> simp [s]
  · intro D hd
    obtain ⟨a,b,c,t,e,h,k⟩ := fixed_piece runs f g af ag apart ext por D hd
    refine ⟨a,b,c,t,e,?_,k⟩
    intro y hy
    have no := ext y (List.mem_flatMap.mpr ⟨_,hd,hy⟩)
    rw [slots_mem,and_iff_left no,h _ hy]

theorem account_arms
    (r : A → Bool) (S D V H Q : List A) (T : A) (f : A → Bool)
    (arms : List (Bool × A))
    (proj : ∀ z, z ∈ arms ↔ z.2 ∈ S ∨ (z.2 ∈ V ∧ z.1 = f z.2))
    (cover : ∀ y, y ∈ Q ↔ y ∈ S ∨ y ∈ H)
    (share : ∀ y ∈ S, y ∈ H → y = T)
    (no : Apart S D) (vo : Apart V D)
    (sr : ∀ y ∈ S, r y = true) (inV : ∀ y ∈ V, y ∈ Q ∧ r y = true) :
    (∀ z ∈ arms, z.2 ∈ H → Allowed r V f z → z.2 = T) ∧
    (∀ z, z ∈ arms ∨ (z.2 ∈ H ∧ z.2 ∉ D ∧ Allowed r V f z) ↔
      z.2 ∈ Q ∧ z.2 ∉ D ∧ (z.1 = true → r z.2 = true)) := by
  constructor
  · intro z h k a
    exact ((proj z).mp h).elim (fun m => share _ m k) (fun m => (a.2 m.1 m.2).elim)
  · intro z
    rw [proj,cover]
    constructor
    · rintro ((m | ⟨m,e⟩) | ⟨m,k,a⟩)
      · exact ⟨Or.inl m,no _ m,fun _ => sr _ m⟩
      · exact ⟨(cover _).mp (inV _ m).1,vo _ m,fun _ => (inV _ m).2⟩
      · exact ⟨Or.inr m,k,a.1⟩
    · rintro ⟨m,k,a⟩
      rcases m with s | h
      · exact Or.inl (Or.inl s)
      by_cases selected : z.2 ∈ V ∧ z.1 = f z.2
      · exact Or.inl (Or.inr selected)
      · exact Or.inr ⟨h,k,a,fun m e => selected ⟨m,e⟩⟩
#print axioms anchored_arms
end Knuth.Twins

