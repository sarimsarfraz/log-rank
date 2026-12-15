module
public import LogRank.PPTWedge.KernelMass
public import LogRank.PPTWedge.Negative

/-!
# Why both partial-transpose inequalities matter

For the one-sided example the accepting effect is positive even after
partial transpose, while the transposed rejection effect is not positive.
This verification uses no extension theorem.
-/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Wedge
open Matrix Finset Equiv
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


/-- Direct check of the two effects and their partial transposes. -/
theorem rejection {k : ℕ} (hk : 2 ≤ k) :
    let M := Asym.test (Asym.Letters (Fin k))
    M.PosSemidef ∧ (1 - M).PosSemidef ∧ SepPositive M ∧ (pt M).PosSemidef ∧
      ¬(pt (1 - M)).PosSemidef ∧ ¬Measurement M := by
  obtain ⟨hp, hc, hsep⟩ := Asym.properties (Asym.Letters (Fin k))
  have hn := Asym.not_pt (H := Asym.Letters (Fin k)) (by rw [Asym.cardinal]; omega)
  refine ⟨hp, ?_, hsep, hsep.pt_psd, ?_, fun h => hn h.2.2.2⟩
  · convert hc using 2
    congr
    exact Subsingleton.elim _ _
  · intro h
    apply hn
    convert h using 3
    congr
    exact Subsingleton.elim _ _

end LogRank.PPT.Wedge
