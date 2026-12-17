import LaneSwitch
set_option autoImplicit false
namespace Knuth.Twins
open Frontier
universe u
variable {A : Type u} {R : A → A → Prop} {r : A → Bool} {x y : A}
variable {Q D : List A} {a l c d : List (Bool × A)} {i j k m w z h t : Bool × A}

theorem outside_join (aa : Trip (SegmentMove r R) i j a)
    (ll : Trip (SegmentMove r R) k m l) (cc : Trip (SegmentMove r R) w z c)
    (dd : Trip (SegmentMove r R) h t d)
    (ab : SegmentMove r R j k) (bc : SegmentMove r R m w) (cd : SegmentMove r R z h)
    (n : (a ++ c).Nodup)
    (mem : ∀ q, q ∈ a ++ c ↔ q.2 ∈ Q ∧ q.2 ∉ D ∧ (q.1 = true → r q.2 = true))
    (sub : ∀ y ∈ D, y ∈ Q ∧ r y = true) (pair : PairCover D l d) :
    Spliced R r Q i t := by
  have dis : Apart (a ++ c) (l ++ d) := fun u ha hb => ((mem _).mp ha).2.1 ((pair.2 _).mp hb)
  refine ⟨_,trip_append (trip_append (trip_append aa ll ab) cc bc) dd cd,
    four_nodup n pair.1 dis,?_⟩
  intro q
  have reorder : q ∈ a ++ l ++ c ++ d ↔ q ∈ a ++ c ∨ q ∈ l ++ d := by
    simp only [List.mem_append,or_assoc,or_comm,or_left_comm]
  rw [reorder,mem,pair.2]
  constructor
  · rintro (⟨qm,_,qv⟩ | m)
    · exact ⟨qm,qv⟩
    · exact ⟨(sub _ m).1,fun _ => (sub _ m).2⟩
  · intro p
    by_cases u : q.2 ∈ D
    · exact Or.inr u
    · exact Or.inl ⟨p.1,u,p.2⟩

/-- The marked segment D is left completely open. The rest of the traversal
    consists of a forward arm a reaching the left connector and a second
    arm c from the right connector to the last row of the truncated route.
    Both outer arms are disjoint, but may use copies of the same row. -/
theorem fill_gap [DecidableEq A]
    (R : A → A → Prop) (sym : ∀ x y, R x y → R y x) (r : A → Bool)
    (Q D : List A) (Y F M U X P : A)
    (h : D.head? = some F) (t : D.getLast? = some M)
    (sub : ∀ y ∈ D, y ∈ Q ∧ r y = true) (ad : Adjacent R D) (nd : D.Nodup)
    (u : U ∈ D) (x : X ∈ D)
    (a c : List (Bool × A)) (j w : Bool × A) (b : Bool)
    (aa : Trip (SegmentMove r R) (b,Y) j a)
    (cc : Trip (SegmentMove r R) w (false,P) c)
    (n : (a ++ c).Nodup)
    (mem : ∀ q, q ∈ a ++ c ↔ q.2 ∈ Q ∧ q.2 ∉ D ∧ (q.1 = true → r q.2 = true))
    (left : ∀ i, SegmentMove r R j (i,F))
    (right : ∀ i, SegmentMove r R (i,M) w)
    (edge : R P U) :
    Spliced R r Q (b,Y) (!b,X) := by
  have ab : SegmentMove r R (false,P) (false,U) := Or.inr ⟨edge,fun _ _ => rfl⟩
  cases b with
  | true =>
    obtain ⟨l,d,i,k,ll,dd,pair⟩ := regular_lanes R sym r D F M U X h t
      (fun _ m => (sub _ m).2) ad nd u x false
    exact outside_join aa ll cc dd (left i) (right k) ab n mem sub pair
  | false =>
    obtain ⟨l,d,i,k,ll,dd,pair⟩ := switch_lanes R sym r D F M U X h t
      (fun _ m => (sub _ m).2) ad nd u x false
    have pc := (List.reverse_perm c).append_left a
    exact outside_join aa ll (reverse_trip (seg_symm r sym) cc) dd (left i)
      (seg_symm r sym _ _ ab) (seg_symm r sym _ _ (right k)) (pc.nodup_iff.mpr n)
      (fun q => pc.mem_iff.trans (mem q)) sub pair

theorem protect_route
    (R : A → A → Prop) (r : A → Bool)
    (L D W route : List A) (Y J K Z P : A)
    (hd : L.head? = some Y) (lt : L.getLast? = some J)
    (wh : W.head? = some K) (wt : W.getLast? = some Z)
    (nd : (L ++ D ++ W).Nodup)
    (vp : Trip R Z P route) (vn : route.Nodup)
    (vm : ∀ y ∈ route, y ∈ L ++ D ++ W ∧ r y = true)
    (off : Apart route D)
    (a c : List (Bool × A))
    (aa : Adjacent (SegmentMove r R) a) (an : a.Nodup)
    (ah : a.head?.map Prod.snd = L.head?) (at' : a.getLast?.map Prod.snd = L.getLast?)
    (am : ∀ q, q ∈ a ↔ q.2 ∈ L ∧ Allowed r route (fun _ => false) q)
    (ca : Adjacent (SegmentMove r R) c) (cn : c.Nodup)
    (ch : c.head?.map Prod.snd = W.head?) (ct : c.getLast?.map Prod.snd = W.getLast?)
    (cm : ∀ q, q ∈ c ↔ q.2 ∈ W ∧ Allowed r route (fun _ => false) q) :
    ∃ b j k d, Trip (SegmentMove r R) (b,Y) (j,J) a ∧
      Trip (SegmentMove r R) (k,K) (false,P) d ∧ (a ++ d).Nodup ∧
      ∀ q, q ∈ a ++ d ↔ q.2 ∈ L ++ D ++ W ∧ q.2 ∉ D ∧ (q.1 = true → r q.2 = true) := by
  obtain ⟨b,bh⟩ := projected (ah.trans hd)
  obtain ⟨j,jt⟩ := projected (at'.trans lt)
  obtain ⟨k,kh⟩ := projected (ch.trans wh)
  obtain ⟨e,et⟩ := projected (ct.trans wt)
  have n := List.pairwise_append.mp nd
  have n₁ := List.pairwise_append.mp n.1
  have eq : e ≠ false := ((cm _).mp (List.mem_of_getLast? et)).2.2 vp.first
  have edge : SegmentMove r R (e,Z) (false,Z) := Or.inl ⟨rfl,(vm Z vp.first).2,eq⟩
  have cp : Trip (SegmentMove r R) (k,K) (e,Z) c := ⟨kh,et,ca⟩
  refine ⟨b,j,k,_,⟨bh,jt,aa⟩,trip_append cp (straight_trip r vp false) edge,?_,?_⟩
  · rw [List.Nodup,List.pairwise_append,List.pairwise_append]
    refine ⟨an,⟨cn,straight_nodup false vn,?_⟩,?_⟩
    · intro p hp q hq e;subst q
      have md := (mem_straight false p route).mp hq
      exact ((cm _).mp hp).2.2 md.2 md.1
    · intro p hp q hq e;subst q
      have m := (am _).mp hp
      rcases List.mem_append.mp hq with c | d
      · exact n.2.2 _ (List.mem_append_left D m.1) _ ((cm _).mp c).1 rfl
      · have md := (mem_straight false p route).mp d
        exact m.2.2 md.2 md.1
  · intro q
    rw [List.mem_append,List.mem_append,am,cm,mem_straight]
    constructor
    · rintro (⟨m,v,_⟩ | ⟨m,v,_⟩ | ⟨e,m⟩)
      · exact ⟨List.mem_append_left W (List.mem_append_left D m),fun h => n₁.2.2 _ m _ h rfl,v⟩
      · exact ⟨List.mem_append_right _ m,fun h => n.2.2 _ (List.mem_append_right L h) _ m rfl,v⟩
      · exact ⟨(vm _ m).1,off _ m,fun _ => (vm _ m).2⟩
    · rintro ⟨m,ne,v⟩
      by_cases reserved : q.1 = false ∧ q.2 ∈ route
      · exact Or.inr (Or.inr reserved)
      have ok : Allowed r route (fun _ => false) q := ⟨v,fun m eq => reserved ⟨eq,m⟩⟩
      rcases List.mem_append.mp m with lm | wm
      · exact Or.inl ⟨(List.mem_append.mp lm).resolve_right ne,ok⟩
      · exact Or.inr (Or.inl ⟨wm,ok⟩)

theorem first_bridge (R : A → A → Prop) (r : A → Bool)
    (Q D : List A) (Z X : A) (x : X ∈ D) (off : Z ∉ D)
    (walk : List A) (w : Trip R Z X walk) (wm : ∀ a ∈ walk, a ∈ Q ∧ r a = true) :
    ∃ P U v, Trip R Z P v ∧ (∀ a ∈ v, a ∈ Q ∧ r a = true) ∧ Apart v D ∧ R P U ∧ U ∈ D := by
  obtain ⟨l,U,t,eq,m,apart⟩ := first_hit walk (fun a => a ∈ D) ⟨X,w.last,x⟩
  subst walk
  have ne : l ≠ [] := by
    intro e;subst l
    have eq : U = Z := Option.some.inj w.start
    subst U;exact off m
  obtain ⟨P,hp⟩ := Option.ne_none_iff_exists'.mp
    (show l.getLast? ≠ none from fun e => ne (List.getLast?_eq_none_iff.mp e))
  have lh : l.head? = some Z := by
    cases l with
    | nil => contradiction
    | cons y l => exact w.start
  have h := adjacent_append_parts l _ w.adj
  exact ⟨P,U,l,⟨lh,hp,h.1⟩,fun a ma => wm _ (List.mem_append_left _ ma),apart,h.2.2 P U hp rfl,m⟩

theorem pass_middle [DecidableEq A]
    (R : A → A → Prop) (sym : ∀ x y, R x y → R y x) (r : A → Bool)
    (L D W : List A) (Y J K Z X : A)
    (hd : L.head? = some Y) (lt : L.getLast? = some J) (sj : r J = false)
    (wh : W.head? = some K) (wt : W.getLast? = some Z) (sk : r K = false)
    (dr : ∀ y ∈ D, r y = true) (xm : X ∈ D)
    (adj : Adjacent R (L ++ D ++ W)) (nd : (L ++ D ++ W).Nodup)
    (walk : List A) (w : Trip R Z X walk)
    (wm : ∀ a ∈ walk, a ∈ L ++ D ++ W ∧ r a = true) :
    ∃ b, Spliced R r (L ++ D ++ W) (b,Y) (!b,X) := by
  have n := List.pairwise_append.mp nd
  have n₁ := List.pairwise_append.mp n.1
  have zoff : Z ∉ D := fun m => n.2.2 _ (List.mem_append_right L m) _ (List.mem_of_getLast? wt) rfl
  obtain ⟨P,U,v,p,m,off,pu,um⟩ := first_bridge R r _ D Z X xm zoff walk w wm
  obtain ⟨A₁,ea,aa,ag⟩ := split_runs r L
  obtain ⟨A₂,eb,ba,bg⟩ := split_runs r W
  let runs := A₁ ++ [(true,D)] ++ A₂
  have me : runs.flatMap Prod.snd = L ++ D ++ W := by simp [runs,ea,eb]
  have dne : D ≠ [] := fun e => List.not_mem_nil (e ▸ xm : X ∈ ([] : List A))
  have good : ∀ k ∈ runs, k.2 ≠ [] ∧ ∀ y ∈ k.2, r y = k.1 := by
    intro k mk
    rcases List.mem_append.mp mk with h | h
    · rcases List.mem_append.mp h with t | t
      · exact ag _ t
      · obtain rfl := List.mem_singleton.mp t
        exact ⟨dne,dr⟩
    · exact bg _ h
  obtain ⟨route,rh,rt,ra,rn,rm,rout,ranges⟩ := align_walk_to_runs_support R sym r runs v Z P
    good (me.symm ▸ adj) (me.symm ▸ nd) p.start p.finish p.adj (me.symm ▸ m)
  rw [me] at rm
  have no := rout D (List.mem_append_left A₂ (List.mem_append_right _ List.mem_cons_self)) off
  have ad := adjacent_append_parts _ _ adj
  have ad₁ := adjacent_append_parts L D ad.1
  have rr : ∀ y ∈ route, r y = true := fun y h => (rm _ h).2
  obtain ⟨a,pa,na,ha,ta,ma⟩ := sweep R r route (fun _ => false) A₁ ag aa
    (ea.symm ▸ ad₁.1) (ea.symm ▸ n₁.1) rr (by
      intro l h
      obtain ⟨u,m,t,e,b⟩ := ranges l (List.mem_append_left _ (List.mem_append_left _ h))
      exact ⟨u,m,t,false,e,b,fun _ _ => rfl⟩)
  obtain ⟨c,pc,nc,hc,tc,mc⟩ := sweep R r route (fun _ => false) A₂ bg ba
    (eb.symm ▸ ad.2.1) (eb.symm ▸ n.2.1) rr (by
      intro l h
      obtain ⟨u,m,t,e,b⟩ := ranges l (List.mem_append_right _ h)
      exact ⟨u,m,t,false,e,b,fun _ _ => rfl⟩)
  rw [ea] at ha ta ma
  rw [eb] at hc tc mc
  obtain ⟨b,j,k,d,ap,dp,no',mem⟩ := protect_route R r L D W route Y J K Z P hd lt wh wt nd
    ⟨rh,rt,ra⟩ rn rm no a c pa na ha ta ma pc nc hc tc mc
  obtain ⟨F,fh⟩ := Option.ne_none_iff_exists'.mp
    (show D.head? ≠ none from fun e => dne (List.head?_eq_none_iff.mp e))
  obtain ⟨M,mt⟩ := Option.ne_none_iff_exists'.mp
    (show D.getLast? ≠ none from fun e => dne (List.getLast?_eq_none_iff.mp e))
  have jm := ad₁.2.2 J F lt fh
  have mk := ad.2.2 M K (by rw [List.getLast?_append,mt];rfl) wh
  refine ⟨b, fill_gap R sym r _ D Y F M U X P fh mt
    (fun y hy => ⟨List.mem_append_left _ (List.mem_append_right _ hy),dr _ hy⟩)
    ad₁.2.1 n₁.2.1 um xm a d _ _ b ap dp no' mem ?_ ?_ pu⟩
  · exact fun i => Or.inr ⟨jm,fun e => (Bool.false_ne_true (sj.symm.trans e)).elim⟩
  · exact fun i => Or.inr ⟨mk,fun _ e => (Bool.false_ne_true (sk.symm.trans e)).elim⟩

#print axioms pass_middle
end Knuth.Twins

