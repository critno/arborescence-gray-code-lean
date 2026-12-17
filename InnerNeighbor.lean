import TwinStart
set_option autoImplicit false
namespace Knuth.Twins
open Frontier
universe u
variable {A : Type u} {R : A → A → Prop} {r : A → Bool}
variable {x y z : A} {i j k t : Bool × A} {B L V : List A}

theorem Spliced.glue (p : Spliced R r B i j) (q : Spliced R r L k t)
    (n : (B ++ L).Nodup) (e : SegmentMove r R j k) : Spliced R r (B ++ L) i t := by
  obtain ⟨a,ha,na,ma⟩ := p
  obtain ⟨b,hb,nb,mb⟩ := q
  refine ⟨a ++ b,⟨by simp [List.head?_append,ha.start],by simp [List.getLast?_append,hb.finish],
    ?_⟩,?_,?_⟩
  · refine adjacent_append _ _ ha.adj hb.adj ?_
    intro u v hu hv
    have eu := Option.some.inj (ha.finish.symm.trans hu)
    have ev := Option.some.inj (hb.start.symm.trans hv)
    subst u;subst v;exact e
  · rw [List.Nodup,List.pairwise_append]
    refine ⟨na,nb,?_⟩
    intro u hu v hv eq
    subst v
    exact (List.pairwise_append.mp n).2.2 u.2 ((ma u).mp hu).1 _ ((mb u).mp hv).1 rfl
  · intro u;simp only [List.mem_append,ma,mb,or_and_right]

theorem pair_left (R : A → A → Prop) (sym : ∀ x y, R x y → R y x) (r : A → Bool)
    (B : List A) (x : A) (b : Bool) (endX : B.getLast? = some x)
    (all : ∀ y ∈ B, r y = true) (ad : Adjacent R B) (nd : B.Nodup) :
    Spliced R r B (b,x) (!b,x) := by
  have m : ∀ z : Bool × A, z ∈ rungExcursion b B.reverse ↔ z.2 ∈ B := by
    intro z
    rw [excursion_mem,List.mem_reverse]
  refine ⟨rungExcursion b B.reverse,⟨by simp [excursion_head,endX],
    by simp [excursion_last,endX],seg_rows r _ (excursion_adj R sym _ _ (adjacent_reverse sym _ ad))
      (fun z hz => all _ ((m z).mp hz))⟩,excursion_nodup _ _
        (List.pairwise_reverse.mpr (nd.imp fun e => Ne.symm e)),?_⟩
  intro z
  rw [m]
  exact ⟨fun h => ⟨h,fun _ => all _ h⟩,And.left⟩

theorem chain_tail (R : A → A → Prop) (r : A → Bool)
    (middle post : List A) (z : A)
    (all : ∀ y ∈ middle, r y = true) (ad : Adjacent R (middle ++ z::post))
    (nd : (middle ++ z::post).Nodup)
    (pair : ∀ c, Spliced R r (z::post) (c,z) (!c,z)) (b : Bool) :
    ∃ first, (middle ++ z::post).head? = some first ∧
      Spliced R r (middle ++ z::post) (b,first) (flipCount b (middle.length+1),z) := by
  induction middle generalizing b with
  | nil => exact ⟨z,rfl,pair b⟩
  | cons a l ih =>
    have pieces := adjacent_append_parts [a] (l ++ z::post) ad
    obtain ⟨f,fh,p⟩ := ih (fun y m => all _ (List.mem_cons_of_mem _ m)) pieces.2.1
      (List.nodup_cons.mp nd).2 (!b)
    have an := all a List.mem_cons_self
    have base : Spliced R r [a] (b,a) (!b,a) :=
      ⟨[(b,a),(!b,a)],⟨rfl,rfl,⟨Or.inl ⟨rfl,an,by change b ≠ !b;cases b <;> decide⟩,trivial⟩⟩,
        by cases b <;> simp,by
          intro w;cases w with
          | mk v u =>
            by_cases e : u = a
            · subst u; cases v <;> cases b <;> simp [an]
            · cases v <;> cases b <;> simp [e]⟩
    exact ⟨a,rfl,base.glue p nd (Or.inr ⟨pieces.2.2 a f rfl fh,fun _ _ => rfl⟩)⟩

theorem front_pair [DecidableEq A]
    (R : A → A → Prop) (sym : ∀ x y, R x y → R y x) (r : A → Bool)
    (left middle post : List A) (x y z : A) (b : Bool)
    (all : ∀ u ∈ left ++ [x] ++ middle, r u = true)
    (ad : Adjacent R ((left ++ [x]) ++ (middle ++ y::post)))
    (nd : ((left ++ [x]) ++ (middle ++ y::post)).Nodup)
    (tl : (y::post).getLast? = some z)
    (walk : List A) (w : Trip R z y walk) (wm : ∀ u ∈ walk, u ∈ y::post ∧ r u = true) :
    Spliced R r ((left ++ [x]) ++ (middle ++ y::post)) (b,x)
      (flipCount (!b) (middle.length+1),y) := by
  have a := adjacent_append_parts _ _ ad
  have n := List.pairwise_append.mp nd
  have before := pair_left R sym r (left ++ [x]) x b List.getLast?_concat
    (fun _ m => all _ (List.mem_append_left _ m)) a.1 n.1
  have pair : ∀ c, Spliced R r (y::post) (c,y) (!c,y) := by
    intro c
    obtain ⟨p,d,hp,pt,pa,pn,pm,e⟩ := row_walk_splice R sym r (y::post) walk y z y rfl tl
      (adjacent_append_parts _ _ a.2.1).2.1 (List.pairwise_append.mp n.2.1).2.1
      w.start w.finish w.adj wm c
    have eq := e rfl
    subst d
    exact ⟨p,⟨hp,pt,pa⟩,pn,pm⟩
  obtain ⟨f,fh,p⟩ := chain_tail R r middle post y
    (fun _ m => all _ (List.mem_append_right _ m)) a.2.1 n.2.1 pair (!b)
  exact before.glue p nd (Or.inr ⟨a.2.2 x f List.getLast?_concat fh,fun _ _ => rfl⟩)

theorem move_cut
    (R : A → A → Prop) (sym : ∀ x y, R x y → R y x) (r : A → Bool)
    (last tail : List A) (y T Z : A) (hd : last.head? = some y) (tl : last.getLast? = some T)
    (all : ∀ u ∈ last, r u = true) (a : Adjacent R last)
    (walk : List A) (w : Trip R Z T walk) (wm : ∀ u ∈ walk, u ∈ T::tail ∧ r u = true) :
    ∃ v, Trip R Z y v ∧ ∀ u ∈ v, u ∈ last ++ tail ∧ r u = true := by
  obtain ⟨pre,eq⟩ := List.getLast?_eq_some_iff.mp w.finish
  subst walk
  have back := reverse_trip sym (show Trip R y T last from ⟨hd,tl,a⟩)
  refine ⟨_,redirect (r := []) w back,?_⟩
  intro u hu
  rcases List.mem_append.mp hu with hm | hm
  · have h := wm u (List.mem_append_left _ hm)
    refine ⟨?_,h.2⟩
    rcases List.mem_cons.mp h.1 with e | eu
    · subst u;exact List.mem_append_left _ (List.mem_of_getLast? tl)
    · exact List.mem_append_right _ eu
  · have m := List.mem_reverse.mp hm
    exact ⟨List.mem_append_left _ m,all _ m⟩

theorem span_between {N X : A} {S : List A} (m : N ∈ S) (x : X ∈ S) (ne : N ≠ X) :
    ∃ left mid right a b, S = left ++ (a::mid) ++ b::right ∧
      ((a=N ∧ b=X) ∨ (a=X ∧ b=N)) := by
  obtain ⟨left,after,e⟩ := split_point N S m
  subst S
  rcases List.mem_append.mp x with u | v
  · obtain ⟨l,r,h⟩ := split_point X left u
    subst left
    exact ⟨l,r,after,X,N,rfl,Or.inr ⟨rfl,rfl⟩⟩
  · have amen := (List.mem_cons.mp v).resolve_left (Ne.symm ne)
    obtain ⟨l,r,h⟩ := split_point X after amen
    subst after
    exact ⟨left,l,r,N,X,by simp [List.append_assoc],Or.inl ⟨rfl,rfl⟩⟩

theorem before_head {Y a b : A} {left mid right : List A}
    (hd : (left ++ a::mid ++ b::right).head? = some Y)
    (n : (left ++ a::mid ++ b::right).Nodup)
    (ne : a ≠ Y) : Y ∉ a::mid ++ [b] := by
  cases left with
  | nil =>
    have he : a = Y := Option.some.inj hd
    exact (ne he).elim
  | cons c l =>
    have he : c = Y := Option.some.inj hd
    subst c
    have no := (List.nodup_cons.mp n).1
    intro m
    apply no
    change Y ∈ (l ++ a::mid) ++ b::right
    rcases List.mem_append.mp m with h | h
    · exact List.mem_append_left _ (List.mem_append_right _ h)
    · exact List.mem_append_right _ (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp h)))

/-- A second eligible neighbor inside the initial prefix always repairs the
    fixed-start requirement. No parity or orientation input is needed. -/
theorem inside_neighbor [DecidableEq A]
    (R : A → A → Prop) (sym : ∀ x y, R x y → R y x) (r : A → Bool)
    (S tail : List A) (Y X N T Z : A)
    (sh : S.head? = some Y) (st : S.getLast? = some T)
    (sx : X ∈ S) (sn : N ∈ S)
    (xy : X ≠ Y) (ny : N ≠ Y) (nx : N ≠ X) (yn : R Y N)
    (sr : ∀ y ∈ S, r y = true)
    (adj : Adjacent R (S ++ tail)) (nd : (S ++ tail).Nodup)
    (tz : (T::tail).getLast? = some Z)
    (walk : List A) (w : Trip R Z T walk) (wm : ∀ a ∈ walk, a ∈ T::tail ∧ r a = true) :
    Spliced R r (S ++ tail) (true,Y) (false,X) ∨ Spliced R r (S ++ tail) (true,N) (false,X) := by
  have sa := (adjacent_append_parts _ _ adj).1
  have ns := (List.pairwise_append.mp nd).1
  obtain ⟨left,mid,right,a,b,e,orient⟩ := span_between sn sx nx
  subst S
  have na : a ≠ Y := by
    rcases orient with ⟨h,_⟩ | ⟨h,_⟩
    · subst a;exact ny
    · subst a;exact xy
  have ztl := tz
  let core := a::mid ++ [b]
  have eqC : left ++ a::mid ++ b::right = left ++ core ++ right := by
    simp [core,List.append_assoc]
  by_cases even : ∃ k, mid.length = k+k
  · left
    obtain ⟨k,ek⟩ := even
    have nc := before_head sh ns na
    have mc : ∀ u ∈ core, u ∈ left ++ a::mid ++ b::right := by
      intro u hu;rw [eqC];exact List.mem_append_left _ (List.mem_append_right _ hu)
    rw [eqC] at ns sa
    have cn := (List.pairwise_append.mp (List.pairwise_append.mp ns).1).2.1
    have ca := (adjacent_append_parts _ _ (adjacent_append_parts _ _ sa).1).2.1
    have cp : Trip R a b core := ⟨rfl,List.getLast?_concat,ca⟩
    have branch : ∃ v, Trip R N X v ∧ v.Nodup ∧ Y ∉ v ∧ v.length = k+k+2 ∧
        ∀ u ∈ v, u ∈ left ++ a::mid ++ b::right := by
      rcases orient with ⟨ha,hb⟩ | ⟨ha,hb⟩
      · subst a;subst b
        exact ⟨core,cp,cn,nc,by simp [core,ek],mc⟩
      · subst a;subst b
        exact ⟨core.reverse,reverse_trip sym cp,List.pairwise_reverse.mpr (cn.imp fun h => Ne.symm h),
          fun h => nc (List.mem_reverse.mp h),by simp [core,ek],
          fun _ m => mc _ (List.mem_reverse.mp m)⟩
    obtain ⟨v,vh,vn,vy,vl,vu⟩ := branch
    have av : Adjacent R (Y::v) := by
      change Adjacent R ([Y] ++ v)
      apply adjacent_append _ _ (by trivial) vh.adj
      intro i j hi hj
      have ei : Y = i := Option.some.inj hi
      have ej := Option.some.inj (vh.start.symm.trans hj)
      subst i;subst j;exact yn
    have vt : (Y::v).getLast? = some X := by
      change ([Y] ++ v).getLast? = some X
      rw [List.getLast?_append,vh.finish];rfl
    obtain ⟨p,ph,pt,pa,pn,pm⟩ := parity_splice_interior_separator R sym r
      _ tail (Y::v) walk Y X T Z sh st adj nd sr rfl vt av (List.nodup_cons.mpr ⟨vy,vn⟩)
      (fun u hu => (List.mem_cons.mp hu).elim
        (fun h => h.symm ▸ List.mem_reverse.mp (List.mem_of_getLast? (by simpa only [List.getLast?_reverse] using sh)))
        (vu u))
      ⟨k+1,by rw [List.length_cons,vl];omega⟩ ztl w.start w.finish w.adj wm
    exact ⟨p,⟨ph,pt,pa⟩,pn,pm⟩
  · right
    have odd : ∃ k, mid.length+1 = k+k := by
      refine ⟨(mid.length+1)/2,?_⟩
      have ne : mid.length ≠ mid.length/2 + mid.length/2 := fun h => even ⟨_,h⟩
      omega
    obtain ⟨k,ek⟩ := odd
    have bt : (b::right).getLast? = some T :=
      (suffix_trip (show Trip R Y T _ from ⟨sh,st,sa⟩)).finish
    have ba := (adjacent_append_parts _ _ sa).2.1
    have br : ∀ u ∈ b::right, r u = true := fun u hu => sr _ (List.mem_append_right _ hu)
    obtain ⟨route,rp,rm⟩ := move_cut R sym r (b::right) tail b T Z rfl bt br ba walk w wm
    have bz : (b::(right ++ tail)).getLast? = some Z := by
      change ((b::right) ++ tail).getLast? = some Z
      change ([T] ++ tail).getLast? = some Z at tz
      rw [List.getLast?_append,bt]
      rw [List.getLast?_append] at tz
      exact tz
    have eq : (left ++ a::mid ++ b::right) ++ tail =
        (left ++ [a]) ++ (mid ++ b::(right ++ tail)) := by simp [List.append_assoc]
    have all : ∀ u ∈ left ++ [a] ++ mid, r u = true := by
      intro u hu
      apply sr u
      exact List.mem_append_left _ (by simpa [List.append_assoc] using hu)
    rw [eq] at adj nd ⊢
    have f := fun c => front_pair R sym r left mid (right ++ tail) a b Z c all adj nd bz route rp rm
    rcases orient with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · subst a;subst b
      simpa only [ek,flipCount_even,Bool.not_true] using f true
    · subst a;subst b
      apply Spliced.rev sym
      simpa only [ek,flipCount_even,Bool.not_false] using f false
#print axioms inside_neighbor
end Knuth.Twins

