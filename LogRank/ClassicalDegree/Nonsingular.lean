module
public import LogRank.ClassicalDegree.OrthogonalWeyl

/-!
# Central quotient estimates for arbitrary nonsingular quadratic forms
-/

@[expose] public section
noncomputable section
namespace LogRank.ClassicalDegree
open Module
open scoped Classical

variable {F m : Type} [Field F] [Finite F] [Fintype m] [DecidableEq m]
  {Q : QuadraticForm F (m → F)}

/-- The quadratic-space estimate in all dimensions starting at three.
The single-pair cases use a nonzero value on the anisotropic tail. -/
theorem nonsingular_order (h : Nonsingular Q) (hm : 3 ≤ Fintype.card m) :
    QuotientOrder (specialO Q) 162 ∧ QuotientOrder (_root_.commutator (specialO Q)) 162 := by
  obtain ⟨n,t,q,hd,ht,ha,⟨e⟩⟩ := h.model
  have hh : QuotientOrder (orthogonal (Fin n) q) 162 ∧
      QuotientOrder (_root_.commutator (orthogonal (Fin n) q)) 162 := by
    by_cases hn : 2 ≤ n
    · exact orthogonal_order (by rw [Fintype.card_fin]; omega)
        (by rw [Fintype.card_fin,Fintype.card_fin]; omega) q
    have hn' : n = 1 := by omega
    subst n
    let _ : Nonempty (Fin t) := ⟨⟨0,by omega⟩⟩
    exact One.order q 1 ht (fun hq => one_ne_zero (ha _ hq))
  exact ⟨hh.1.transport e,hh.2.transport (derivedEquiv e)⟩

end LogRank.ClassicalDegree
