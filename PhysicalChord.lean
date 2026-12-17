import ReservedArms
set_option autoImplicit false
namespace Knuth.Twins
open Frontier
universe u
variable {A : Type u}

def RouteAround (R : A → A → Prop) (r : A → Bool) (runs : List (Bool × List A))
    (Z T : A) (route : List A) : Prop :=
    Trip R Z T route ∧ route.Nodup ∧
    (∀ y ∈ route, y ∈ runs.flatMap Prod.snd ∧ r y = true) ∧
    ∀ D, (true,D) ∈ runs → Band route D

theorem route_around (R : A → A → Prop) (sym : ∀ x y, R x y → R y x) (r : A → Bool)
    (runs : List (Bool × List A))
    (good : ∀ c ∈ runs, c.2 ≠ [] ∧ ∀ y ∈ c.2, r y = c.1)
    (adj : Adjacent R (runs.flatMap Prod.snd)) (nd : (runs.flatMap Prod.snd).Nodup)
    (Z T : A) (walk : List A) (w : Trip R Z T walk)
    (wm : ∀ y ∈ walk, y ∈ runs.flatMap Prod.snd ∧ r y = true) :
    ∃ route, RouteAround R r runs Z T route := by
  obtain ⟨v,h,t,a,n,m,_,k⟩ := align_walk_to_runs_support R sym r runs walk Z T
    good adj nd w.start w.finish w.adj wm
  exact ⟨v,⟨h,t,a⟩,n,m,k⟩

theorem outside_slots [DecidableEq A]
    (S C p q route : List A) (runs : List (Bool × List A))
    (f : A → Bool)
    (occ : ∀ D, (true,D) ∈ runs → Occupation (OuterSlots (p ++ q) S) f D)
    (rng : ∀ D, (true,D) ∈ (true,C)::runs → Band route D)
    (ok : ∀ y ∈ p ++ q, y ∈ S ∨ y ∈ runs.flatMap Prod.snd)
    (off : Apart C (runs.flatMap Prod.snd))
    (clean : ∀ D, (true,D) ∈ runs → Apart (p ++ q) D ∨ Apart route D)
    (good : ∀ c ∈ runs, c.2 ≠ [] ∧ ∀ y ∈ c.2, y ∈ p ++ q → c.1 = true) :
    Marked (OuterSlots (p ++ q) S) route f ((true,C)::runs) ∧ Apart route (OuterSlots (p ++ q) S) := by
  have hit : ∀ y ∈ OuterSlots (p ++ q) S, y ∈ runs.flatMap Prod.snd := by
    intro y m
    have h := slots_mem.mp m
    exact (ok _ h.1).resolve_left h.2
  have ext : Apart (OuterSlots (p ++ q) S) C := fun y h => off.symm y (hit y h)
  constructor
  · intro D hd
    refine ⟨?_,rng D hd,?_⟩
    · rcases List.mem_cons.mp hd with e | h
      · have eq : D = C := congrArg Prod.snd e
        subst D
        exact ⟨[],[],C,false,rfl,fun y hy => by simp [ext.symm _ hy],by simp⟩
      · exact occ D h
    · rcases List.mem_cons.mp hd with e | h
      · have eq : D = C := congrArg Prod.snd e
        subst D; exact Or.inl ext
      · exact (clean D h).imp (fun a y m => a _ (slots_mem.mp m).1) id
  · intro y m v
    have h := (slots_mem.mp v).1
    obtain ⟨c,hc,k⟩ := List.mem_flatMap.mp (hit _ v)
    have s := (good c hc).2 y k h
    exact (clean c.2 (by simpa [← s] using hc)).elim (fun d => d _ h k) (fun d => d _ m k)

theorem physical_chord [DecidableEq A]
    (R : A → A → Prop) (sym : ∀ x y, R x y → R y x) (r : A → Bool)
    (L B tail : List A) (runs : List (Bool × List A)) (Y X T Z : A)
    (sh : (L ++ [T]).head? = some Y)
    (sr : ∀ y ∈ L ++ [T] ++ B, r y = true)
    (adj : Adjacent R (L ++ [T] ++ B ++ tail)) (nd : (L ++ [T] ++ B ++ tail).Nodup)
    (tz : tail.getLast? = some Z)
    (ft : runs.flatMap Prod.snd = tail)
    (good : ∀ c ∈ (true,T::B)::runs, c.2 ≠ [] ∧ ∀ y ∈ c.2, r y = c.1)
    (alt : Adjacent Ne (((true,T::B)::runs).map Prod.fst))
    (route : List A) (vp : RouteAround R r ((true,T::B)::runs) Z T route)
    (p q D : List A) (P Q U V : A)
    (pp : Trip R Y P p) (qq : Trip R X Q q) (pn : p.Nodup) (qn : q.Nodup)
    (apart : Apart p q) (ur : ∀ y ∈ p ++ q, r y = true)
    (ok : ∀ y ∈ p ++ q, y ∈ L ++ [T] ∨ y ∈ tail)
    (por : Portions p q runs)
    (clean : ∀ E, (true,E) ∈ runs → Apart (p ++ q) E ∨ Apart route E)
    (dm : (true,D) ∈ runs) (doff : Apart route D) (dout : Apart (p ++ q) D)
    (um : U ∈ D) (vm : V ∈ D) (pu : R P U) (qv : R Q V) :
    Spliced R r (L ++ [T] ++ B ++ tail) (true,Y) (false,X) := by
  subst tail
  let S := L ++ [T]
  let tail := runs.flatMap Prod.snd
  let H := (T::B) ++ tail
  let whole := S ++ B ++ tail
  have hQ : whole = L ++ H := by simp [whole,H,S,List.append_assoc]
  have cover : ∀ y, y ∈ whole ↔ y ∈ S ∨ y ∈ H := by
    intro y
    by_cases e : y = T <;> simp [whole,H,S,e,or_assoc]
  have sa := adjacent_append_parts _ _ adj
  have ns := List.pairwise_append.mp nd
  have ext : Apart tail S := fun y m h => ns.2.2 _ (List.mem_append_left _ h) _ m rfl
  have sr' : ∀ y ∈ S, r y = true := fun y m => sr _ (List.mem_append_left _ m)
  have hnd : H.Nodup := (List.pairwise_append.mp (show (L ++ H).Nodup by rw [← hQ];exact nd)).2.1
  have had : Adjacent R H := (adjacent_append_parts _ _ (show Adjacent R (L ++ H) by
    rw [← hQ];exact adj)).2.1
  have wt : H.getLast? = some Z := by unfold H tail;rw [List.getLast?_append,tz];rfl
  have share : ∀ y ∈ S, y ∈ H → y = T := by
    intro y m h
    rcases List.mem_append.mp m with e | e
    · exact ((List.pairwise_append.mp (show (L ++ H).Nodup by rw [← hQ];exact nd)).2.2 _ e _ h rfl).elim
    · exact List.mem_singleton.mp e
  obtain ⟨a,d,i,j,f,aa,dd,n,ex,proj,occ⟩ := anchored_arms R sym r S p q runs Y X P Q T
    sh List.getLast?_concat sr' (adjacent_append_parts _ _ sa.1).1
    (List.pairwise_append.mp ns.1).1 ext pp qq pn qn apart ur por
  obtain ⟨path,nv,mv,rg⟩ := vp
  have sep : Apart (T::B) tail := fun y h m => (List.pairwise_append.mp hnd).2.2 _ h _ m rfl
  have gg : ∀ c ∈ runs, c.2 ≠ [] ∧ ∀ y ∈ c.2, y ∈ p ++ q → c.1 = true := by
    intro c hc
    have pc := good c (List.mem_cons_of_mem _ hc)
    exact ⟨pc.1,fun y m e => (pc.2 _ m).symm.trans (ur _ e)⟩
  obtain ⟨marked,safe⟩ := outside_slots S (T::B) p q route runs f occ rg ok sep clean gg
  have umem : ∀ y ∈ OuterSlots (p ++ q) S, y ∈ whole ∧ r y = true := by
    intro y h
    have m := slots_mem.mp h
    exact ⟨List.mem_append_right _ ((ok _ m.1).resolve_left m.2),ur _ m.1⟩
  have sub : ∀ y ∈ D, y ∈ whole ∧ r y = true := by
    intro y m
    exact ⟨List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,dm,m⟩),
      (good _ (List.mem_cons_of_mem _ dm)).2 _ m⟩
  obtain ⟨shared,full⟩ := account_arms r S D _ H whole T f _ proj cover share
    (fun y h m => ext y (List.mem_flatMap.mpr ⟨_,dm,m⟩) h)
    (fun y h => dout _ (slots_mem.mp h).1) sr' umem
  have dne := (good _ (List.mem_cons_of_mem _ dm)).1
  obtain ⟨F,fh⟩ := Option.ne_none_iff_exists'.mp (show D.head? ≠ none from
    fun e => dne (List.head?_eq_none_iff.mp e))
  obtain ⟨M,mt⟩ := Option.ne_none_iff_exists'.mp (show D.getLast? ≠ none from
    fun e => dne (List.getLast?_eq_none_iff.mp e))
  have det := tail_exterior R r whole H D _ route T F M Z f _ ((true,T::B)::runs) rfl
    good alt had hnd rfl wt (List.mem_cons_of_mem _ dm) fh mt path nv mv doff safe
    (fun z h => (umem _ h).2) marked shared full
  have dk := block_properties runs Prod.snd R ns.2.1 sa.2.1 _ dm
  exact splice_chord R sym r whole D T F M U V fh mt sub dk.2 dk.1 um vm aa dd n pu qv ex det
#print axioms physical_chord
end Knuth.Twins

