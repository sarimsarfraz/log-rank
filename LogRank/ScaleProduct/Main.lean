module

public import LogRank.ScaleProduct.Regularize

/-!
# Simultaneous stability and concentration of product complements

Regularize the real and imaginary coordinates of each field with a
constant test. This controls the second moment in every real direction.
A real direction on an entire tensor product can be viewed as a matrix
with one index in the factor being replaced. The sum of the squared
lengths of its columns is at most one. The other factors therefore need
only the pointwise norm bound, even when they depend on the same sample.

The proof treats the entire low product as a single factor.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleProduct
open ScaleTransfer ScaleCuts Entropy Real
open scoped Classical

/-- The last change of law needed to replace the complements in the
single-slot corrections. -/
theorem regular_products : ∃ L : ℕ, RegularProducts L := by
  obtain ⟨L,hL⟩ := regularization
  refine ⟨40*(L+1),?_⟩
  intro X J _ _ W _ H _ K D hk hd hs hne hdim μ w s hw
  have hq : 0 ≤ (Fintype.card J : ℝ) := Nat.cast_nonneg _
  obtain ⟨hr,hg⟩ := room_of_growth hd hq hs
  obtain ⟨ν,hν,hw',hs'⟩ := regularize_fields hL hk hd hg hne hdim μ w s hw
  exact ⟨ν,hν,fun j => (hw' j).stable hk hr hq,hs'.stable hk hr hq,
    fun j _ ht => complement_cost hw' hs' hk hr j ht⟩

#print axioms regular_products

end LogRank.ScaleProduct
