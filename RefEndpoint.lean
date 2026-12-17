import RefEmpty
import RefContract

set_option autoImplicit false
namespace Knuth.Reference

/-- Strong induction uses the number of vertices plus any list covering
    all heads with an alternative incoming label. Labels with head r
    are ignored; parallel arcs are always distinct. -/
theorem full (fuel : Nat) : Smaller fuel := by
  induction fuel using Nat.strongRecOn with
  | ind n ih =>
    intro V E dvs des G r vs xs p nd cov bd inj two lt
    have sub := ih (vs.length + xs.length) lt
    by_cases only : Only G r p
    · exact solve_only G r p only inj two vs xs nd cov bd sub
    obtain ⟨x,bad⟩ := Classical.not_forall.mp only
    obtain ⟨e,bad⟩ := Classical.not_forall.mp bad
    have rt := Classical.byContradiction (show ¬¬ G.tail e.val = r from
      fun nt => bad (fun h => False.elim (nt h)))
    have ne : e ≠ p x := fun h => bad (fun _ => h)
    have solver := aux_solver G r p x e ne inj two vs xs nd cov bd sub
    by_cases row : ∃ t : ParentMap G r, Valid G r t ∧ t x ≠ e
    · apply rows_combine G r p x e rt ne inj two vs xs nd cov bd sub row
      intro live
      by_cases on : Below (auxGraph G r (G.tail (p x).val)) x.val
          (toAux G r x.val (G.tail (p x).val) p) x.val r
      · exact on_seam G r p x e rt ne two solver live on row
      · exact off_seam G r p x e rt inj solver live on
    · exact only_aux G r p x e rt ne inj two solver row

/-- Reference-arc lemma, including the marked-suffix condition.
    No looplessness or usability hypothesis on the reference is needed.
    See root_kept and one_gap for the usual path/cycle formulation. -/
theorem endpoint {V E : Type} (G : Digraph V E) (r : V) [DecidableEq V] [DecidableEq E]
    (vs : List V) (nd : vs.Nodup) (cov : ∀ y, y ∈ vs)
    (p : ParentMap G r) (inj : Injective G r p) (two : Binary G r p)
    (live : ∃ t, Valid G r t) (s : V) (mark : Below G r p r s) :
    ∃ t, GrayFrom G r t ∧ Faithful G r p t ∧ Marked G r p t s :=
  full (vs.length + vs.length + 1) V E G r vs vs p nd cov (fun _ _ _ => cov _)
    inj two (Nat.lt_succ_self _) live s mark

end Knuth.Reference
#print axioms Knuth.Reference.endpoint
#print axioms Knuth.Reference.root_kept
#print axioms Knuth.Reference.one_gap

