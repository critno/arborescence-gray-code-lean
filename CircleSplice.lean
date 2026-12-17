import CircleTools
set_option autoImplicit false
namespace Knuth.Circle
open Reference
variable {V E : Type} (G : Digraph V E) (r : V)
local notation "Head" => {y : V // y ≠ r}
local notation "Tree" => ParentMap G r


variable [DecidableEq V] [DecidableEq E]
theorem even_general
    (vs : List V) (nd : vs.Nodup) (cov : ∀ y, y ∈ vs)
    (x : Head) (e f : {d : E // G.head d = x.val}) (ne : f ≠ e)
    (Q : List Tree) (base : DeletionOrder G r x e Q) (Y X q : Tree)
    (hd : Q.head? = some Y) (tl : Q.getLast? = some q)
    (yf : Y x = f) (qf : q x = f) (vx : Valid G r X) (xf : X x = f)
    (coords : List Head) (dn : coords.Nodup) (cc : ∀ i, i ∈ coords)
    (ev : ∃ k, coords.countP (diffMark G r Y X) = k+k) :
    Front G r x f Q false Y X := by
  classical
  let mark := rowFlag G r x f
  have yr : mark Y = true := (rowFlag_iff _ _ _ _ _).mpr yf
  have xr : mark X = true := (rowFlag_iff _ _ _ _ _).mpr xf
  have vy := ((base.2.1 Y).mp (first_mem hd)).1
  have vq := ((base.2.1 q).mp (List.mem_of_getLast? tl)).1
  have walk : ∀ t : Tree, Valid G r t → t x = f →
      ∃ l, Frontier.Trip (Exchange G r) q t l ∧ ∀ z ∈ l, z ∈ Q ∧ mark z = true := by
    intro t vt tf
    obtain ⟨l,h,w,a,m⟩ := row_walk_exists G r vs nd cov x f q t vq vt qf tf
    refine ⟨l,⟨h,w,a⟩,?_⟩
    intro z hz
    obtain ⟨vz,zf⟩ := m z hz
    exact ⟨(base.2.1 _).mpr ⟨vz,fun eq => ne (zf.symm.trans eq)⟩,(rowFlag_iff _ _ _ _ _).mpr zf⟩
  obtain ⟨S,D,eq,rows,rest⟩ := Twins.split_open mark Q
  subst Q
  by_cases sx : X ∈ S
  · have sh : S.head? = some Y := by cases S with | nil => contradiction | cons _ _ => exact hd
    obtain ⟨l,st,en,adj,ln,len,m⟩ := simple_hamming_path G r coords dn cc Y X vy vx
    obtain ⟨w,tw,mw⟩ := walk Y vy yf
    have both : ∀ t ∈ l, t ∈ S ++ D ∧ mark t = true := by
      intro t ht
      obtain ⟨vt,one⟩ := m t ht
      have tf := (one x).elim (fun h => h.trans yf) (fun h => h.trans xf)
      exact ⟨(base.2.1 _).mpr ⟨vt,fun h => ne (tf.symm.trans h)⟩,(rowFlag_iff _ _ _ _ _).mpr tf⟩
    obtain ⟨k,hk⟩ := ev
    obtain ⟨front,h,n,c⟩ := Twins.even_row_splice (Exchange G r) (fun _ _ => exchange_symm G r)
      mark S D Y X q sh sx rows rest tl base.2.2 base.1 l ⟨st,en,adj⟩ ln both
      ⟨k,by rw [len,hk]⟩ w tw mw
    exact switch_front mark _ _ Y X yr xr true false front h.start h.finish h.adj n c
  · obtain ⟨w,tw,mw⟩ := walk X vx xf
    have xd := (List.mem_append.mp (mw _ tw.last).1).resolve_left sx
    rcases rest with emp|⟨a,ha,na⟩
    · subst D; contradiction
    obtain ⟨b,front,h,n,c⟩ := Twins.noninitial_splice (Exchange G r) (fun _ _ => exchange_symm G r)
      mark S D Y X a q hd yr ha na tl base.2.2 base.1 xd w tw mw
    cases b with
    | false => exact ⟨front,h.start,h.finish,h.adj,n,c⟩
    | true => exact switch_front mark _ _ Y X yr xr true false front h.start h.finish h.adj n c

end Knuth.Circle
#print axioms Knuth.Circle.even_general

