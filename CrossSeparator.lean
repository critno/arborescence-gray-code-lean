import OuterNeighbor
set_option autoImplicit false
namespace Knuth.Twins
open Frontier
universe u
variable {A : Type u} {R : A → A → Prop} {r : A → Bool}
variable {B C : List A} {i j : Bool × A}

theorem Spliced.transfer (p : Spliced R r B i j) (h : ∀ x, x ∈ B ↔ x ∈ C) :
    Spliced R r C i j := by
  obtain ⟨l,t,n,m⟩ := p
  exact ⟨l,t,n,fun a => by rw [m,h]⟩

theorem pure_start
    (R : A → A → Prop) (sym : ∀ x y, R x y → R y x) (r : A → Bool)
    (pre post : List A) (x u : A) (b : Bool)
    (hd : (pre ++ u::post).head? = some x)
    (row : ∀ y ∈ pre ++ u::post, r y = true)
    (ad : Adjacent R (pre ++ u::post)) (nd : (pre ++ u::post).Nodup) :
    Spliced R r (pre ++ u::post) (b,x) (flipCount b (pre.length+1),u) := by
  have pair : ∀ c, Spliced R r (u::post) (c,u) (!c,u) := by
    intro c
    have n : (u::post).Nodup := (List.pairwise_append.mp nd).2.1
    have q := pair_left R sym r (u::post).reverse u c (by rw [List.getLast?_reverse]; rfl)
      (fun y m => row _ (List.mem_append_right _ (List.mem_reverse.mp m)))
      (adjacent_reverse sym _ (adjacent_append_parts _ _ ad).2.1)
      (List.pairwise_reverse.mpr (n.imp fun e => Ne.symm e))
    exact q.transfer (fun _ => List.mem_reverse)
  obtain ⟨f,fh,p⟩ := chain_tail R r pre post u (fun y m => row _ (List.mem_append_left _ m))
    ad nd pair b
  have eq := Option.some.inj (hd.symm.trans fh)
  subst f;exact p

theorem flip_same (b : Bool) (n m k : Nat) (h : n+m = k+k) :
    flipCount b (n+1) = flipCount b (m+1) := by
  by_cases e : n = n/2 + n/2
  · have f : m = m/2 + m/2 := by omega
    rw [e,f,flipCount,flipCount,flipCount_even,flipCount_even]
  · have f : m+1 = (m+1)/2 + (m+1)/2 := by omega
    have g : n+1 = (n+1)/2 + (n+1)/2 := by omega
    rw [g,f,flipCount_even,flipCount_even]

theorem odd_start
    (R : A → A → Prop) (sym : ∀ x y, R x y → R y x) (r : A → Bool)
    (L : List A) (Y K u : A) (hd : L.head? = some Y) (tl : L.getLast? = some K)
    (row : ∀ y ∈ L, r y = true) (ad : Adjacent R L) (nd : L.Nodup)
    (odd : ∃ k, L.length = k+k+1) (um : u ∈ L) :
    ∃ b, Spliced R r L (true,Y) (b,u) ∧ Spliced R r L (true,K) (b,u) := by
  obtain ⟨pre,post,eq⟩ := split_point u L um
  subst L
  obtain ⟨k,hk⟩ := odd
  refine ⟨_,pure_start R sym r pre post Y u true hd row ad nd,?_⟩
  have eq : (pre ++ u::post).reverse = post.reverse ++ u::pre.reverse := by
    simp [List.reverse_append,List.append_assoc]
  have rev : Spliced R r (pre ++ u::post).reverse (true,K)
      (flipCount true (post.reverse.length+1),u) := by
    rw [eq]
    apply pure_start R sym r post.reverse pre.reverse K u true
    · rw [← eq,List.head?_reverse,tl]
    · rw [← eq];exact fun y m => row y (List.mem_reverse.mp m)
    · rw [← eq];exact adjacent_reverse sym _ ad
    · rw [← eq];exact List.pairwise_reverse.mpr (nd.imp fun e => Ne.symm e)
  simp only [List.length_reverse] at rev
  simp only [List.length_append,List.length_cons] at hk
  rw [flip_same true pre.length post.length k (by omega)]
  exact rev.transfer (fun _ => List.mem_reverse)

theorem Spliced.wrap (sym : ∀ x y, R x y → R y x)
    (X : A) (xr : r X = true) (nx : X ∉ B)
    (p : Spliced R r B i j)
    (e : SegmentMove r R (true,X) i) (f : SegmentMove r R j (false,X)) :
    Spliced R r (X::B) (true,X) (false,X) := by
  obtain ⟨d,t,n,m⟩ := p
  have left : Trip (SegmentMove r R) (true,X) (true,X) [(true,X)] := ⟨rfl,rfl,trivial⟩
  have right : Trip (SegmentMove r R) (false,X) (false,X) [(false,X)] := ⟨rfl,rfl,trivial⟩
  obtain ⟨tr,nr⟩ := join_three (seg_symm r sym) left right t.adj
    (by simp) n (by simp) (by intro y hy; simp at hy;subst y;simp)
    (by
      intro y hy
      have ny : y.2 ≠ X := fun h => nx (h ▸ ((m y).mp hy).1)
      exact ⟨fun h => ny (congrArg Prod.snd (List.mem_singleton.mp h)),
        fun h => ny (congrArg Prod.snd (List.mem_singleton.mp h))⟩)
    (by intro h;have h₀ := t.start;rw [h] at h₀;cases h₀)
    (fun a ha => Option.some.inj (t.start.symm.trans ha) ▸ e)
    (fun a ha => Option.some.inj (t.finish.symm.trans ha) ▸ f)
  refine ⟨_,tr,nr,?_⟩
  rintro ⟨b,v⟩
  by_cases h : v = X
  · subst v;cases b <;> simp [xr]
  · cases b <;> simp [m,h]

/-- An odd initial block before X can exit through *any* row chord to
    D with a further walk to the final row.  Take the last crossing of a
    bypass.  Both orientations of L have the same track at the chord;
    whichever track the far end of D returns on selects the start. -/
theorem odd_cross [DecidableEq A]
    (R : A → A → Prop) (sym : ∀ x y, R x y → R y x) (r : A → Bool)
    (L D : List A) (Y X Z : A)
    (lh : L.head? = some Y) (lr : ∀ y ∈ L, r y = true) (xr : r X = true)
    (tl : (X::D).getLast? = some Z) (adj : Adjacent R (L ++ X::D)) (nd : (L ++ X::D).Nodup)
    (odd : ∃ k, L.length = k+k+1)
    (l : List A) (path : Trip R Y Z l) (pm : ∀ a ∈ l, a ∈ L ++ X::D ∧ r a = true) (avoid : X ∉ l) :
    Spliced R r (L ++ X::D) (true,Y) (false,X) ∨ Spliced R r (L ++ X::D) (true,X) (false,X) := by
  have ad := adjacent_append_parts _ _ adj
  have n := List.pairwise_append.mp nd
  have zl : Z ∉ L := fun m => n.2.2 _ m Z (List.mem_of_getLast? tl) rfl
  have ym : Y ∈ L := List.mem_reverse.mp (List.mem_of_getLast? (by simpa using lh))
  obtain ⟨pre,u,post,eq,um,off⟩ := last_hit l (fun a => a ∈ L) ⟨Y,path.first,ym⟩
  subst l
  have tail := suffix_trip path
  cases post with
  | nil =>
    have h : u = Z := Option.some.inj tail.finish
    subst u;exact (zl um).elim
  | cons v post =>
    have suffix : Trip R v Z (v::post) := suffix_trip (p := [u]) tail
    have sm : ∀ a ∈ v::post, a ∈ D ∧ r a = true := by
      intro a ha
      have ha' := List.mem_append_right pre (List.mem_cons_of_mem u ha)
      have h := pm a ha'
      refine ⟨(List.mem_cons.mp ((List.mem_append.mp h.1).resolve_left (off a ha))).resolve_left ?_,h.2⟩
      intro e;subst a;exact avoid ha'
    have dt : D.getLast? = some Z := by
      cases D with
      | nil => exact (List.not_mem_nil (sm v List.mem_cons_self).1).elim
      | cons h t => exact tl
    obtain ⟨H,dh⟩ : ∃ H, D.head? = some H := by
      apply Option.ne_none_iff_exists'.mp
      intro e
      have h := List.head?_eq_none_iff.mp e
      rw [h] at dt;cases dt
    obtain ⟨K,lt⟩ : ∃ K, L.getLast? = some K := by
      apply Option.ne_none_iff_exists'.mp
      intro e
      have h := List.getLast?_eq_none_iff.mp e
      rw [h] at lh;cases lh
    have ku : R K X := ad.2.2 _ _ lt rfl
    have ar := adjacent_append_parts [X] D ad.2.1
    have xh : R X H := ar.2.2 _ _ rfl dh
    have uv : R u v := tail.adj.1
    have nd' : (L ++ D).Nodup := by
      rw [List.Nodup,List.pairwise_append]
      exact ⟨n.1,(List.nodup_cons.mp n.2.1).2,
        fun a ha b hb => n.2.2 a ha b (List.mem_cons_of_mem _ hb)⟩
    have nx : X ∉ L ++ D := by
      intro h
      rcases List.mem_append.mp h with h | h
      · exact n.2.2 _ h X List.mem_cons_self rfl
      · exact (List.nodup_cons.mp n.2.1).1 h
    obtain ⟨b,fromY,fromK⟩ := odd_start R sym r L Y K u lh lt lr ad.1 n.1 odd um
    have rev := reverse_trip sym suffix
    obtain ⟨q,c,qh,qt,qa,qn,qm,_⟩ := row_walk_splice R sym r D (v::post).reverse H Z v dh dt
      ar.2.1 (List.nodup_cons.mp n.2.1).2 rev.start rev.finish rev.adj
      (fun y m => sm y (List.mem_reverse.mp m)) (!b)
    rw [Bool.not_not] at qt
    have back : Spliced R r D (b,v) (c,H) := Spliced.rev sym ⟨q,⟨qh,qt,qa⟩,qn,qm⟩
    have link : SegmentMove r R (b,u) (b,v) := Or.inr ⟨uv,fun _ _ => rfl⟩
    cases c with
    | false =>
      right
      have body := fromK.glue back nd' link
      have p := Spliced.wrap sym X xr nx body (Or.inr ⟨sym _ _ ku,fun _ _ => rfl⟩)
        (Or.inr ⟨sym _ _ xh,fun _ _ => rfl⟩)
      exact p.transfer (by intro y; simp only [List.mem_append,List.mem_cons];simp only [or_comm,or_left_comm,or_assoc])
    | true =>
      left
      have body := fromY.glue back nd' link
      have xpair := pair_left R sym r [X] X true rfl
        (fun y m => (List.mem_singleton.mp m).symm ▸ xr) (by trivial) (by simp)
      have na : ((L ++ D) ++ [X]).Nodup := by
        rw [List.Nodup,List.pairwise_append]
        exact ⟨nd',by simp,fun z hz _ mx e => nx ((e.trans (List.mem_singleton.mp mx)) ▸ hz)⟩
      have p := body.glue xpair na (Or.inr ⟨sym _ _ xh,fun _ _ => rfl⟩)
      exact p.transfer (by intro y; simp only [List.mem_append,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false];simp only [or_comm,or_left_comm,or_assoc])

theorem start_or_x_separates [DecidableEq A]
    (R : A → A → Prop) (sym : ∀ x y, R x y → R y x) (r : A → Bool)
    (L D : List A) (Y X Z : A)
    (lh : L.head? = some Y) (lr : ∀ y ∈ L, r y = true) (xr : r X = true)
    (tl : (X::D).getLast? = some Z) (adj : Adjacent R (L ++ X::D)) (nd : (L ++ X::D).Nodup)
    (walk : List A) (w : Trip R Z X walk) (wm : ∀ a ∈ walk, a ∈ X::D ∧ r a = true) :
    Spliced R r (L ++ X::D) (true,Y) (false,X) ∨
    Spliced R r (L ++ X::D) (true,X) (false,X) ∨
    (∀ l, Trip R Y Z l → (∀ a ∈ l, a ∈ L ++ X::D ∧ r a = true) → X ∈ l) := by
  by_cases even : ∃ k, L.length = k+k
  · left
    obtain ⟨k,ek⟩ := even
    have pair : ∀ c, Spliced R r (X::D) (c,X) (!c,X) := by
      intro c
      obtain ⟨p,b,hp,pt,pa,pn,pm,e⟩ := row_walk_splice R sym r (X::D) walk X Z X rfl tl
        (adjacent_append_parts _ _ adj).2.1 (List.pairwise_append.mp nd).2.1
        w.start w.finish w.adj wm c
      have eq := e rfl
      subst b
      exact ⟨p,⟨hp,pt,pa⟩,pn,pm⟩
    obtain ⟨f,hf,s⟩ := chain_tail R r L D X lr adj nd pair true
    rw [List.head?_append,lh] at hf
    have eq : Y = f := Option.some.inj hf
    subst f
    rw [ek,flipCount,flipCount_even] at s
    exact s
  · have h : L.length ≠ L.length/2 + L.length/2 := fun e => even ⟨_,e⟩
    have odd : ∃ k, L.length = k+k+1 := ⟨L.length/2,by omega⟩
    by_cases a : Spliced R r (L ++ X::D) (true,Y) (false,X)
    · exact Or.inl a
    by_cases b : Spliced R r (L ++ X::D) (true,X) (false,X)
    · exact Or.inr (Or.inl b)
    right;right
    intro l path pm
    by_cases na : X ∈ l
    · exact na
    exact ((odd_cross R sym r L D Y X Z lh lr xr tl adj nd odd l path pm na).elim a b).elim

#print axioms start_or_x_separates

/-- A single statement for one run or many: S is the entire first row
    run, D is either empty or starts with a singleton. If both X and Y
    are admissible starts, failure of both splices forces the cut X. -/
theorem x_separates [DecidableEq A]
    (R : A → A → Prop) (sym : ∀ x y, R x y → R y x) (r : A → Bool)
    (S D : List A) (Y X Z : A)
    (sh : S.head? = some Y) (sx : X ∈ S) (xy : X ≠ Y)
    (sr : ∀ y ∈ S, r y = true)
    (first : D = [] ∨ ∃ a, D.head? = some a ∧ r a = false)
    (tz : (S ++ D).getLast? = some Z) (zr : r Z = true)
    (adj : Adjacent R (S ++ D)) (nd : (S ++ D).Nodup)
    (walk : List A) (w : Trip R Z Y walk)
    (wm : ∀ a ∈ walk, a ∈ S ++ D ∧ r a = true) :
    Spliced R r (S ++ D) (true,Y) (false,X) ∨ Spliced R r (S ++ D) (true,X) (false,X) ∨
    (∀ l, Trip R Y Z l → (∀ a ∈ l, a ∈ S ++ D ∧ r a = true) → X ∈ l) := by
  have cut : Spliced R r (S ++ D) (true,Y) (false,X) ∨
      ∃ T left right, S = left ++ [T] ++ right ∧ X ∈ left ++ [T] ∧
        ∃ v, Trip R Z T v ∧ ∀ a ∈ v, a ∈ T::(right ++ D) ∧ r a = true := by
    rcases first with eq | ⟨F,fh,sf⟩
    · subst D;right
      obtain ⟨left,e⟩ := List.getLast?_eq_some_iff.mp (show S.getLast? = some Z by simpa using tz)
      subst S
      exact ⟨Z,left,[],by simp,sx,[Z],⟨rfl,rfl,trivial⟩,
        fun a m => ⟨by simpa using m,(List.mem_singleton.mp m).symm ▸ zr⟩⟩
    · have dt : D.getLast? = some Z := by
        cases D with
        | nil => cases fh
        | cons z zs =>
          cases e : (z::zs).getLast? with
          | none => cases List.getLast?_eq_none_iff.mp e
          | some t => rw [List.getLast?_append,e] at tz; exact tz
      rcases splice_or_separator_all R sym r S D Y X F Z sh sx xy sr fh sf dt zr adj nd
        with win | ⟨T,left,right,e,m,_,all⟩
      · exact Or.inl (win true false)
      right
      subst S
      have pre : (left ++ [T]).head? = some Y := by simpa [List.head?_append] using sh
      have pres : ∀ y ∈ left ++ [T], r y = true := fun y hy => sr _ (List.mem_append_left _ hy)
      rw [List.append_assoc (left ++ [T]) right D] at nd adj wm
      have sep := all Z (Or.inl rfl)
      exact ⟨T,left,right,rfl,m,reached_separator R sym r left (right ++ D) T Y Z pre pres
        (adjacent_append_parts _ _ adj).1 (List.pairwise_append.mp nd).1
        (fun l hl h => sep l hl (by simpa only [List.append_assoc] using h)) walk w wm⟩
  rcases cut with ok | ⟨T,left,right,e,m,v,t,mv⟩
  · exact Or.inl ok
  subst S
  obtain ⟨L,after,eq⟩ := split_point X _ m
  have head : L.head? = some Y := by
    cases L with
    | nil =>
      rw [eq] at sh
      exact (xy (Option.some.inj sh)).elim
    | cons y l =>
      rw [eq] at sh
      exact sh
  have pt : (X::after).getLast? = some T := by
    have u : Trip R Y T (L ++ X::after) :=
      ⟨by rw [List.head?_append,head];rfl,by rw [← eq];exact List.getLast?_concat,by
        rw [← eq];exact (adjacent_append_parts _ _ (adjacent_append_parts _ _ adj).1).1⟩
    exact (suffix_trip u).finish
  rw [eq,List.append_assoc (L ++ X::after),List.append_assoc L] at tz adj nd ⊢
  rw [eq] at sr
  have pre : ∀ y ∈ L ++ X::after, r y = true := fun y m => sr _ (List.mem_append_left _ m)
  have full : Trip R Y Z (L ++ (X::after) ++ (right ++ D)) :=
    ⟨by simp [List.head?_append,head],by rw [List.append_assoc];exact tz,by
      rw [List.append_assoc];exact adj⟩
  have post := suffix_trip (p := L) (z := X) (r := after ++ (right ++ D))
    (show Trip R Y Z (L ++ X::(after ++ (right ++ D))) by
      simpa only [List.append_assoc,List.cons_append] using full)
  obtain ⟨route,hv,hm⟩ := move_cut R sym r (X::after) (right ++ D) X T Z rfl pt
    (fun a ma => pre _ (List.mem_append_right _ ma))
    (adjacent_append_parts _ _ (adjacent_append_parts _ _ full.adj).1).2.1 v t mv
  exact start_or_x_separates R sym r L (after ++ (right ++ D)) Y X Z head
    (fun a ma => pre _ (List.mem_append_left _ ma))
    (pre X (List.mem_append_right _ List.mem_cons_self)) post.finish adj nd route hv hm

#print axioms x_separates
end Knuth.Twins

