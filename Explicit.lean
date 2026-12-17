import General

set_option autoImplicit false
namespace Knuth

private theorem indexed {A : Type} {R : A → A → Prop}
    {L : List A} (h : Adjacent R L) :
    ∀ i : Nat, ∀ lt : i+1 < L.length, R (L[i]'(by omega)) (L[i+1]'lt) := by
  induction L with
  | nil => intro i lt;simp at lt
  | cons a l ih =>
    cases l with
    | nil => intro i lt;simp at lt
    | cons b l =>
      intro i lt
      cases i with
      | zero => exact h.1
      | succ i =>
        exact ih h.2 i (Nat.lt_of_succ_lt_succ lt)

/-- Standalone statement: any simple directed path starting at the root
    is allowed when at least one spanning out-arborescence exists. The
    prescribed path does not constrain any listing member after the first.
    Here validity, successive pairs, arc labels and containment are expanded. -/
theorem explicit_listing {nv ne : Nat} (G : Digraph (Fin nv) (Fin ne)) (r : Fin nv)
    (path : List (Fin ne))
    (hp : ∃ y, Walk G r y path ∧ (path.map G.tail ++ [y]).Nodup)
    (live : ∃ a : ParentMap G r, ∀ v, ∃ k, climb G r a k v = r) :
    ∃ L : List (ParentMap G r),
      L.Nodup ∧
      (∀ a : ParentMap G r, a ∈ L ↔ ∀ v, ∃ k, climb G r a k v = r) ∧
      (∀ i : Nat, ∀ lt : i+1 < L.length,
        ∃ x : {v : Fin nv // v ≠ r},
          ((L[i]'(by omega)) x).val ≠ ((L[i+1]'lt) x).val ∧
          ∀ y : {v : Fin nv // v ≠ r}, y ≠ x →
            ((L[i]'(by omega)) y).val = ((L[i+1]'lt) y).val) ∧
      ∃ a rest, L = a :: rest ∧ ∀ e ∈ path, ∃ x, (a x).val = e := by
  obtain ⟨a,va⟩ := live
  obtain ⟨L,nd,cover,adj,head⟩ := path_prescribed G r path hp
    (feasible_root_path G r a va path hp)
  exact ⟨L,nd,cover,indexed adj,head⟩

/-- The path-free formulation has no connectivity premise. In the
    absence of trees the enumeration is empty. -/
theorem unrestricted {nv ne : Nat} (G : Digraph (Fin nv) (Fin ne)) (r : Fin nv) :
    ∃ L : List (ParentMap G r), L.Nodup ∧ (∀ a, a ∈ L ↔ Valid G r a) ∧
      Adjacent (Exchange G r) L := by
  by_cases live : ∃ a, Valid G r a
  · obtain ⟨a,va⟩ := live
    obtain ⟨L,nd,cover,adj,_⟩ := path_prescribed G r [] ⟨r,.nil _,by simp⟩
      ⟨a,va,by simp [Extends]⟩
    exact ⟨L,nd,cover,adj⟩
  · exact ⟨[],by simp,fun a => iff_of_false (by simp) (fun va => live ⟨a,va⟩),by trivial⟩

end Knuth
#check Knuth.general
#check Knuth.explicit_listing
#print axioms Knuth.general
#print axioms Knuth.path_prescribed
#print axioms Knuth.explicit_listing
#print axioms Knuth.unrestricted

