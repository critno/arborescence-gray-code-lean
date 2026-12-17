import RootPeel
set_option autoImplicit false
namespace Knuth
variable {V E : Type} (G : Digraph V E) (r : V) [DecidableEq V]
local notation "Tree" => ParentMap G r
local notation "Head" => {y : V // y ≠ r}

omit [DecidableEq V] in
theorem chosen_identify (a : Tree) (x : Head) {d : E}
    (hd : Chosen G r a d) (hx : G.head d = x.val) : (a x).val = d := by
  obtain ⟨y,rfl⟩ := hd
  have eq : y = x := Subtype.ext ((a y).property.symm.trans hx)
  subst y
  rfl

theorem no_chosen_loop (a : Tree) (ha : Valid G r a) (x : Head) :
    G.tail (a x).val ≠ x.val := by
  intro eq
  have lt := validDepth_pred G r a ha x
  rw [eq] at lt
  omega

/- Contract the vertex x into its chosen predecessor z.  The retained arcs
    are precisely the original labelled arcs not entering x.  In particular,
    parallel arcs created by projection are not merged. -/
namespace Fuse
variable (x : {y : V // y ≠ r})
abbrev Node := {y : V // y ≠ x.val}
abbrev Label := {d : E // G.head d ≠ x.val}
def root : Node r x := ⟨r,Ne.symm x.property⟩
variable (e : {d : E // G.head d = x.val}) (ok : G.tail e.val ≠ x.val)
def π (y : V) : Node r x := if h : y = x.val then ⟨G.tail e.val,ok⟩ else ⟨y,h⟩
def D : Digraph (Node r x) (Label G r x) :=
  ⟨fun d => π G r x e ok (G.tail d.val),fun d => ⟨G.head d.val,d.property⟩⟩
local notation "new" => D G r x e ok
local notation "ρ" => root r x
local notation "small" => ParentMap new ρ
local notation "tiny" => {y : Node r x // y ≠ ρ}

@[simp] theorem pi_x : π G r x e ok x.val = ⟨G.tail e.val,ok⟩ := by simp [π]
@[simp] theorem pi_kept (y : V) (h : y ≠ x.val) : π G r x e ok y = ⟨y,h⟩ := by simp [π,h]
@[simp] theorem pi_root : π G r x e ok r = ρ := pi_kept G r x e ok r (Ne.symm x.property)

def lower (y : Head) (h : y ≠ x) : tiny :=
  ⟨⟨y.val,fun eq => h (Subtype.ext eq)⟩,fun eq => y.property (congrArg Subtype.val eq)⟩

def raise (u : tiny) : Head := ⟨u.val.val,fun eq => u.property (Subtype.ext eq)⟩
omit [DecidableEq V] in
theorem raise_ne (u : tiny) : raise r x u ≠ x := fun eq =>
  u.val.property (congrArg Subtype.val eq)

def project (a : Tree) : small :=
  fun u =>
    let d := a (raise r x u)
    ⟨⟨d.val,fun h => u.val.property (d.property.symm.trans h)⟩,Subtype.ext d.property⟩

def lift (b : small) : Tree :=
  fun y => if h : y = x then h.symm ▸ e
    else ⟨(b (lower r x y h)).val.val,congrArg Subtype.val (b (lower r x y h)).property⟩

@[simp] theorem lift_x (b : small) : lift G r x e ok b x = e := by simp [lift]
theorem lift_away (b : small) (y : Head) (h : y ≠ x) :
    (lift G r x e ok b y).val = (b (lower r x y h)).val.val := by simp [lift,h]
theorem lift_old (b : small) (u : tiny) :
    (lift G r x e ok b (raise r x u)).val = (b u).val.val :=
  lift_away G r x e ok b _ (raise_ne r x u)

theorem lift_project (a : Tree) (ax : a x = e) :
    lift G r x e ok (project G r x e ok a) = a := by
  funext y
  by_cases h : y = x
  · subst y; rw [lift_x,ax]
  · apply Subtype.ext
    rw [lift_away _ _ _ _ _ _ _ h]
    rfl

theorem lift_inj {a b : small} (h : lift G r x e ok a = lift G r x e ok b) : a = b := by
  funext y
  apply Subtype.ext
  apply Subtype.ext
  rw [← lift_old G r x e ok a y,← lift_old G r x e ok b y,h]

theorem project_reach (a : Tree) (ax : a x = e) {y : V} (h : Reach G r a y) :
    Reach new ρ (project G r x e ok a) (π G r x e ok y) := by
  induction h with
  | root => rw [pi_root]; exact .root
  | step u h ih =>
    by_cases hx : u = x
    · subst u
      rw [ax,pi_kept _ _ _ _ _ _ ok] at ih
      rw [pi_x]; exact ih
    · rw [pi_kept _ _ _ _ _ _ (show u.val ≠ x.val from fun eq => hx (Subtype.ext eq))]
      exact .step (lower r x u hx) ih

theorem project_valid (a : Tree) (ha : Valid G r a) (ax : a x = e) :
    Valid new ρ (project G r x e ok a) := by
  rw [valid_iff_reach]
  intro y
  have h := project_reach G r x e ok a ax ((valid_iff_reach G r a).mp ha y.val)
  rw [pi_kept _ _ _ _ _ _ y.property] at h
  exact h

theorem expand_reach (b : small) (z : V)
    (h : Reach G r (lift G r x e ok b) (π G r x e ok z).val) :
    Reach G r (lift G r x e ok b) z := by
  by_cases hz : z = x.val
  · subst z
    apply Reach.step x
    rw [lift_x]
    rw [pi_x] at h
    exact h
  · rw [pi_kept _ _ _ _ _ _ hz] at h
    exact h

theorem lift_reach (b : small) {v : Node r x} (h : Reach new ρ b v) :
    Reach G r (lift G r x e ok b) v.val := by
  induction h with
  | root => exact .root
  | step y h ih =>
    apply Reach.step (raise r x y)
    rw [lift_old]
    exact expand_reach G r x e ok b _ ih

theorem lift_valid (b : small) (hb : Valid new ρ b) :
    Valid G r (lift G r x e ok b) := by
  rw [valid_iff_reach]
  intro z
  exact expand_reach G r x e ok b z (lift_reach G r x e ok b
    ((valid_iff_reach new ρ b).mp hb _))

theorem lift_exchange (a b : small) (h : Exchange new ρ a b) :
    Exchange G r (lift G r x e ok a) (lift G r x e ok b) := by
  obtain ⟨u,ne,eq⟩ := h
  refine ⟨raise r x u,?_,?_⟩
  · rw [lift_old,lift_old]
    exact fun h => ne (Subtype.ext h)
  · intro y hy
    by_cases h : y = x
    · subst y; rw [lift_x,lift_x]
    · rw [lift_away _ _ _ _ _ _ _ h,lift_away _ _ _ _ _ _ _ h]
      exact congrArg Subtype.val (eq (lower r x y h)
        (fun hu => hy (congrArg (raise r x) hu)))

theorem walk_project {s t : V} {p : List E} (w : Walk G s t p)
    (fixed : ∀ d ∈ p, G.head d = x.val → d = e.val)
    (nd : (p.map G.head).Nodup) :
    ∃ p' : List (Label G r x), Walk new (π G r x e ok s) (π G r x e ok t) p' ∧
      (∀ z ∈ p', z.val ∈ p) ∧ (∀ d ∈ p, d = e.val ∨ ∃ z ∈ p', z.val = d) ∧
      (p'.map (new).head).Nodup := by
  induction w with
  | nil y => exact ⟨[],.nil _,by simp,by simp,by simp⟩
  | @cons d t ds w ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    obtain ⟨p',w',mem,all,nn⟩ := ih (fun z hz => fixed _ (List.mem_cons_of_mem _ hz)) nd.2
    by_cases hx : G.head d = x.val
    · have eq := fixed d List.mem_cons_self hx
      have same : π G r x e ok (G.tail d) = π G r x e ok (G.head d) := by
        rw [hx,pi_x,eq,pi_kept _ _ _ _ _ _ ok]
      rw [same]
      refine ⟨p',w',fun z hz => List.mem_cons_of_mem _ (mem z hz),?_,nn⟩
      intro g hg
      rcases List.mem_cons.mp hg with rfl | h
      · exact Or.inl eq
      · exact all g h
    · let z : Label G r x := ⟨d,hx⟩
      have hh : π G r x e ok (G.head d) = (new).head z := pi_kept _ _ _ _ _ _ hx
      rw [hh] at w'
      refine ⟨z::p',Walk.cons (G := new) z w',?_,?_,?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with eq | h
        · subst v; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (mem _ h)
      · intro g hg
        rcases List.mem_cons.mp hg with eq | h
        · exact Or.inr ⟨z,List.mem_cons_self,eq.symm⟩
        · rcases all _ h with he | ⟨v,hv,eq⟩
          · exact Or.inl he
          · exact Or.inr ⟨v,List.mem_cons_of_mem _ hv,eq⟩
      · rw [List.map_cons,List.nodup_cons]
        refine ⟨?_,nn⟩
        intro mh
        obtain ⟨v,hv,ev⟩ := List.mem_map.mp mh
        exact nd.1 (List.mem_map.mpr ⟨v.val,mem v hv,congrArg Subtype.val ev⟩)

theorem path_project (p : List E) (hp : RootPath G r p)
    (a : Tree) (ax : a x = e) (sel : Extends G r a p) :
    ∃ p' : List (Label G r x), RootPath new ρ p' ∧
      ∀ b : small, Extends new ρ b p' → Extends G r (lift G r x e ok b) p := by
  obtain ⟨t,w,h⟩ := hp
  rw [walk_vertices G w,List.nodup_cons] at h
  obtain ⟨p',wp,sub,all,nd⟩ := walk_project G r x e ok w (by
    intro d hd hx
    have eq := chosen_identify G r a x (sel d hd) hx
    rw [ax] at eq
    exact eq.symm) h.2
  rw [pi_root] at wp
  refine ⟨p',⟨_,wp,?_⟩,?_⟩
  · rw [walk_vertices new wp,List.nodup_cons]
    refine ⟨?_,nd⟩
    intro hm
    obtain ⟨z,hz,he⟩ := List.mem_map.mp hm
    exact h.1 (List.mem_map.mpr ⟨z.val,sub z hz,congrArg Subtype.val he⟩)
  · intro b hb d hd
    rcases all d hd with eq | ⟨z,hz,eq⟩
    · exact ⟨x,by rw [lift_x,eq]⟩
    · obtain ⟨y,hy⟩ := hb z hz
      exact ⟨raise r x y,(lift_old G r x e ok b y).trans ((congrArg Subtype.val hy).trans eq)⟩

theorem lift_all (p : List E)
    (fixed : ∀ a : Tree, Valid G r a → a x = e)
    (b : small) (tl : List small) (nd : (b::tl).Nodup)
    (cov : ∀ u, u ∈ b::tl ↔ Valid new ρ u)
    (adj : Adjacent (Exchange new ρ) (b::tl)) (sel : Extends G r (lift G r x e ok b) p) :
    ∃ l, ListsAll G r p l := by
  refine ⟨(b::tl).map (lift G r x e ok),?_,?_,
    adjacent_map _ (lift_exchange G r x e ok) _ adj,_,_,rfl,sel⟩
  · exact nodup_map_mem _ _ nd (fun _ _ _ _ => lift_inj G r x e ok)
  · intro t
    constructor
    · intro ht
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
      exact lift_valid G r x e ok q ((cov q).mp hq)
    · intro ht
      have eq := fixed t ht
      exact List.mem_map.mpr ⟨_,(cov _).mpr (project_valid G r x e ok t ht eq),
        lift_project G r x e ok t eq⟩

theorem size_shrinks (vs : List V) (nd : vs.Nodup) (cov : ∀ y, y ∈ vs) :
    (select (fun y => y ≠ x.val) vs).length < vs.length := by
  let ws := select (fun y => y ≠ x.val) vs
  have h : (x.val :: ws.map Subtype.val).Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_,nodup_map_mem _ _ (nodup_select _ _ nd) (fun _ _ _ _ => Subtype.ext)⟩
    intro hm
    obtain ⟨v,_,eq⟩ := List.mem_map.mp hm
    exact v.property eq
  have b := nd_cover_bound (ys := vs) h (fun y _ => cov y)
  rw [List.length_cons,List.length_map] at b
  exact b

theorem fuse_smaller [DecidableEq E] (vs : List V) (n : Nat)
    (nd : vs.Nodup) (cov : ∀ y, y ∈ vs) (bd : TreeBound G r n)
    (ih : SmallerA (vs.length+n)) : SolvesA new ρ := by
  have bound := tree_bound_lift G r new ρ bd (lift G r x e ok)
    (fun _ _ _ _ => lift_inj G r x e ok) (lift_valid G r x e ok)
  have sz := size_shrinks r x vs nd cov
  exact ih _ _ new ρ (select (fun y => y ≠ x.val) vs) n (nodup_select _ _ nd)
    (fun y => (mem_select _ _ y).mpr (cov _)) bound (Nat.add_lt_add_right sz n)

end Fuse

/-- A forced arc at any head can be contracted. Its tail need not be the
    root or even lie on the prescribed path. -/
theorem A_step_forced [DecidableEq E] (vs : List V) (n : Nat)
    (nd : vs.Nodup) (cov : ∀ y, y ∈ vs)
    (bd : TreeBound G r n) (ih : SmallerA (vs.length+n))
    (x : Head) (e : {d : E // G.head d = x.val})
    (fixed : ∀ a : Tree, Valid G r a → a x = e) : SolvesA G r := by
  intro p hp live
  obtain ⟨a,ha⟩ := live
  obtain ⟨w,hw,sel⟩ := feasible_root_path G r a ha p hp
  have wx := fixed w hw
  have ok := no_chosen_loop G r w hw x
  rw [wx] at ok
  obtain ⟨p',hp',ret⟩ := Fuse.path_project G r x e ok p hp w wx sel
  have S := Fuse.fuse_smaller G r x e ok vs n nd cov bd ih
  obtain ⟨_,hn,hc,hj,b,tl,rfl,hb⟩ := S p' hp' ⟨_,Fuse.project_valid G r x e ok w hw wx⟩
  exact Fuse.lift_all G r x e ok p fixed b tl hn hc hj (ret b hb)

end Knuth
#print axioms Knuth.A_step_forced
#print axioms Knuth.Fuse.path_project
#print axioms Knuth.Fuse.lift_exchange
