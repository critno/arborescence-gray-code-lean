import TwinAlternative
set_option autoImplicit false
namespace Knuth.Gate
open Frontier
variable {A : Type} {R : A → A → Prop} {Y X y x : A} {P Q : List A} {K : A → Prop}

structure Clique (R : A → A → Prop) (K : A → Prop) : Prop where
  edge : ∀ a b, K a → K b → a ≠ b → R a b
  spare : ∀ a b, ∃ c, K c ∧ c ≠ a ∧ c ≠ b

def Even (R : A → A → Prop) (Y X : A) : Prop :=
  ∃ p, Trip R Y X p ∧ p.Nodup ∧ ∃ k, p.length = k+k+1

def Separates (R : A → A → Prop) (K : A → Prop) (Y X : A) : Prop :=
  ∃ T, ∀ a, K a → a ≠ T →
    (∀ p, Trip R Y a p → T ∈ p) ∧ (∀ p, Trip R X a p → T ∈ p)

theorem trip_rev (sym : ∀ a b, R a b → R b a) (h : Trip R Y X P) :
    Trip R X Y P.reverse :=
  ⟨by rw [List.head?_reverse,h.finish],by rw [List.getLast?_reverse,h.start],
    adjacent_reverse sym P h.adj⟩

theorem stop_first (py : Trip R Y y P) (pn : P.Nodup) (ky : K y) :
    ∃ a p, K a ∧ Trip R Y a p ∧ p.Nodup ∧
      (∀ u ∈ p, u ∈ P) ∧ (∀ u ∈ p, K u → u = a) := by
  obtain ⟨f,a,r,eq,ka,early⟩ := first_hit P K ⟨y,py.last,ky⟩
  subst P
  refine ⟨a,f ++ [a],ka,prefix_trip py,?_,?_,?_⟩
  · rw [List.append_cons] at pn
    exact (List.pairwise_append.mp pn).1
  · intro u h
    rw [List.append_cons]
    exact List.mem_append_left _ h
  · intro u h ku
    rcases List.mem_append.mp h with m|m
    · exact (early u m ku).elim
    exact List.mem_singleton.mp m

theorem trip_join (py : Trip R Y y P) (px : Trip R x X Q) (edge : R y x) :
    Trip R Y X (P ++ Q) := by
  refine ⟨by simp [List.head?_append,py.start],by simp [List.getLast?_append,px.finish],
    adjacent_append _ _ py.adj px.adj ?_⟩
  intro a b ha hb
  have eq := Option.some.inj (py.finish.symm.trans ha)
  have eq' := Option.some.inj (px.start.symm.trans hb)
  rw [← eq,← eq']
  exact edge

theorem two_to_even (sym : ∀ a b, R a b → R b a) (cl : Clique R K)
    (py : Trip R Y y P) (px : Trip R X x Q) (pn : P.Nodup) (qn : Q.Nodup)
    (apart : Apart P Q) (ky : K y) (kx : K x) : Even R Y X := by
  obtain ⟨a,p,ka,hp,np,sp,fp⟩ := stop_first py pn ky
  obtain ⟨b,q,kb,hq,nq,sq,fq⟩ := stop_first px qn kx
  have pq : Apart p q := fun t m n => apart _ (sp t m) (sq t n)
  have ab : a ≠ b := fun eq => pq a hp.last (eq.symm ▸ hq.last)
  have nd : (p ++ q.reverse).Nodup := List.pairwise_append.mpr
    ⟨np,List.pairwise_reverse.mpr (nq.imp fun h => Ne.symm h),fun t m u n eq =>
      pq _ m (eq.symm ▸ List.mem_reverse.mp n)⟩
  have rev := trip_rev sym hq
  by_cases odd : ∃ k, (p ++ q.reverse).length = k+k+1
  · exact ⟨_,trip_join hp rev (cl.edge _ _ ka kb ab),nd,odd⟩
  obtain ⟨c,kc,ca,cb⟩ := cl.spare a b
  have cp : c ∉ p := fun m => ca (fp _ m kc)
  have cq : c ∉ q := fun m => cb (fq _ m kc)
  have bridge := trip_join (P := [c]) (Y := c) (y := c) ⟨rfl,rfl,trivial⟩ rev (cl.edge _ _ kc kb cb)
  refine ⟨_,trip_join hp bridge (cl.edge _ _ ka kc (Ne.symm ca)),?_,(p.length + q.length)/2,?_⟩
  · have h := List.pairwise_append.mp nd
    refine List.pairwise_append.mpr ⟨h.1,
      List.nodup_cons.mpr ⟨fun m => cq (List.mem_reverse.mp m),h.2.1⟩,?_⟩
    intro t m u n eq
    subst u
    rcases List.mem_cons.mp n with e|h'
    · subst t;exact cp m
    exact h.2.2 t m t h' rfl
  · have h : (p ++ q.reverse).length ≠ (p.length+q.length)/2 + (p.length+q.length)/2 + 1 :=
      fun eq => odd ⟨_,eq⟩
    simp only [List.length_append,List.length_reverse,List.length_cons,List.length_nil] at h ⊢
    omega

theorem cut_from_one (sym : ∀ a b, R a b → R b a)
    (cl : Clique R K) {u T : A} (ku : K u) (ut : u ≠ T)
    (hit : ∀ p, Trip R u Y p → T ∈ p)
    (a : A) (ka : K a) (at' : a ≠ T) (l : List A) (h : Trip R Y a l) : T ∈ l := by
  have rv := trip_rev sym h
  by_cases e : u = a
  · subst a;exact List.mem_reverse.mp (hit _ rv)
  have m := hit _ (trip_join (P := [u]) (Y := u) (y := u) ⟨rfl,rfl,trivial⟩ rv (cl.edge _ _ ku ka e))
  exact List.mem_reverse.mp ((List.mem_cons.mp m).resolve_left (Ne.symm ut))

open Twins
theorem oriented (sym : ∀ a b, R a b → R b a) (cl : Clique R K)
    (py : Trip R Y y P) (pn : P.Nodup) (ky : K y) (miss : X ∉ P) :
    Even R Y X ∨ Separates R K Y X := by
  obtain ⟨a,p,ka,hp,np,sp,fp⟩ := stop_first py pn ky
  obtain ⟨u,ku,ua,ux⟩ := cl.spare a X
  let S := u :: p.reverse
  have ra := trip_rev sym hp
  have len : 1 < S.length := by
    obtain ⟨l,eq⟩ := List.head?_eq_some_iff.mp hp.start
    simp [S,eq]
  have sn : S.Nodup := by
    refine List.nodup_cons.mpr ⟨?_,List.pairwise_reverse.mpr (np.imp fun h => Ne.symm h)⟩
    intro m
    exact ua (fp _ (List.mem_reverse.mp m) ku)
  have xs : X ∉ S := by
    intro m
    exact miss (sp _ (List.mem_reverse.mp ((List.mem_cons.mp m).resolve_left (Ne.symm ux))))
  have ts : Trip R u Y S := trip_join (P := [u]) (y := u) ⟨rfl,rfl,trivial⟩ ra (cl.edge _ _ ku ka ua)
  have spine : Spine R (indexRow S X) S.length := ⟨index_inj X sn xs,index_adj X ts.adj⟩
  have z0 := index_start S X _ ts.start
  have z1 : indexRow S X 1 = a := index_start _ X _ ra.start
  have zm : indexRow S X (S.length-1) = Y := by
    have h := ts.finish
    rw [List.getLast?_eq_getElem?] at h
    simp [indexRow,h]
  have zn := index_end S X
  rcases two_paths_or_separator_all spine (b := 1) (by decide) len with (d|d) | ⟨t,lo,hi,sep⟩
  · obtain ⟨p',q,h,k,hp',kq,apart,_,_⟩ := d
    rw [z0,zm] at h
    rw [z1,zn] at k
    exact Or.inl (two_to_even sym cl (trip_rev sym h) (trip_rev sym k)
      (List.pairwise_reverse.mpr (hp'.imp fun e => Ne.symm e))
      (List.pairwise_reverse.mpr (kq.imp fun e => Ne.symm e))
      (fun w m n => apart _ (List.mem_reverse.mp m) (List.mem_reverse.mp n)) ku ka)
  · obtain ⟨p',q,h,k,hp',kq,apart,_,_⟩ := d
    rw [z1,zm] at h
    rw [z0,zn] at k
    exact Or.inl (two_to_even sym cl (trip_rev sym h) (trip_rev sym k)
      (List.pairwise_reverse.mpr (hp'.imp fun e => Ne.symm e))
      (List.pairwise_reverse.mpr (kq.imp fun e => Ne.symm e))
      (fun w m n => apart _ (List.mem_reverse.mp m) (List.mem_reverse.mp n)) ka ku)
  · let T := indexRow S X t
    have ut : u ≠ T := by
      intro eq
      have := spine.inj 0 t (by omega) (by omega) (z0.trans eq)
      omega
    have hitY : ∀ l, Trip R u Y l → T ∈ l := by
      intro l h
      by_cases e : t = S.length-1
      · have ty : T = Y := by unfold T;rw [e];exact zm
        rw [ty];exact h.last
      exact sep (S.length-1) (by omega) (by omega) l (by rw [z0,zm];exact h)
    have hitX : ∀ l, Trip R u X l → T ∈ l := by
      intro l h
      exact sep S.length hi (Nat.le_refl _) l (by rw [z0,zn];exact h)
    exact Or.inr ⟨T,fun w kw wt => ⟨cut_from_one sym cl ku ut hitY w kw wt,
      cut_from_one sym cl ku ut hitX w kw wt⟩⟩

theorem triangle_alternative (sym : ∀ a b, R a b → R b a)
    (cl : Clique R K) (xy : X ≠ Y) (reach : ∃ a p, K a ∧ Trip R Y a p) :
    Even R Y X ∨ Separates R K Y X := by
  obtain ⟨u,w,ku,h⟩ := reach
  obtain ⟨l,z,q,rfl,hz,no⟩ := last_hit w (fun v => v = Y ∨ v = X)
    ⟨Y,h.first,Or.inl rfl⟩
  have leg := suffix_trip h
  obtain ⟨p,f,t,ad,n,m⟩ := simple_subwalk R _ _ _ leg.start leg.finish leg.adj
  have tp : Trip R z u p := ⟨f,t,ad⟩
  rcases hz with e|e
  · subst z
    exact oriented sym cl tp n ku (fun hit => no X ((List.mem_cons.mp (m _ hit)).resolve_left xy) (Or.inr rfl))
  · subst z
    have miss : Y ∉ p := fun hit => no Y ((List.mem_cons.mp (m _ hit)).resolve_left (Ne.symm xy)) (Or.inl rfl)
    rcases oriented sym cl tp n ku miss with ⟨v,trip,nv,k,len⟩ | ⟨T,c⟩
    · exact Or.inl ⟨_,trip_rev sym trip,List.pairwise_reverse.mpr (nv.imp fun e => Ne.symm e),
        k,by rw [List.length_reverse,len]⟩
    · exact Or.inr ⟨T,fun a ka at' => (c a ka at').symm⟩

end Knuth.Gate

#print axioms Knuth.Gate.triangle_alternative

