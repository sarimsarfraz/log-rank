module
public import LogRank.PPTWedge.Pair

/-! Expanding just two sites recovers the elementary signed volume, up to a fixed constant. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Wedge
open Matrix Finset Equiv
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {S F I : Type} [Fintype S] [Fintype F] [DecidableEq S] [DecidableEq F] {i j : S}
  (h : i ≠ j) (e : I ≃ (F → S × F))

def slice (r : Rest h → Cells S F) (a : Cells S F × Cells S F) : ℂ :=
  orientation (put h r a.1 a.2)

lemma expand (r : Rest h → Cells S F) (x y : I) :
    ((embed e ⊗ₖ embed e) *ᵥ slice h r) (x, y) =
      coeff F * coeff F * volume (Function.uncurry (put h (restWords h r) (e x) (e y))) := by
  rw [mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [kronecker_apply]
  by_cases hx : Function.Injective (e x)
  · by_cases hy : Function.Injective (e y)
    · obtain ⟨a, π, hx⟩ := order_exists hx
      obtain ⟨b, σ, hy⟩ := order_exists hy
      rw [hx, hy, pair_volume]
      simp only [embed_order e _ _ hx, embed_order e _ _ hy, ite_mul, mul_ite, zero_mul, mul_zero]
      simp [slice]
      ring
    · have hz : ¬Function.Injective (Function.uncurry (put h (restWords h r) (e x) (e y))) :=
        fun hp => hy (put_inj h hp).2
      simp [embed_zero e _ hy, volume_zero hz]
  · have hz : ¬Function.Injective (Function.uncurry (put h (restWords h r) (e x) (e y))) :=
      fun hp => hx (put_inj h hp).1
    simp [embed_zero e _ hx, volume_zero hz]

end LogRank.PPT.Wedge
