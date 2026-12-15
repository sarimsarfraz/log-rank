module
public import LogRank.SimpleDegree.Exceptional.OctonionSpec
public import LogRank.SimpleDegree.Exceptional.E7
public import LogRank.SimpleDegree.Exceptional.TwistedE6
public import LogRank.SimpleDegree.Exceptional.Triality

/-! Three purely group-theoretic certificates from one three-dimensional block. -/
@[expose] public section
noncomputable section
namespace LogRank.Exceptional
open Finset
open scoped Classical Pointwise

open Subgroup Matrix
open scoped Matrix MatrixGroups

variable {F k V S : Type} [Field F] [Field k] [AddCommGroup V] [Module F V] [Group S]


theorem linear_certificates [Finite F] [Finite k] [Module.Finite F V] {m n : ℕ}
    {H : Subgroup (V ≃ₗ[F] V)} (e : SL(3,k) →* H) (he : Function.Injective e)
    (hs : Nat.card F ≤ Nat.card k ^ m) (hn : Module.finrank F V = n)
    (hm : m * n^2 ≤ 125000) (h : CentralImage H S) :
    ContainsLinear S ∧ ManySeparated S ∧ FewDifferences S := by
  obtain ⟨p,hp,hk⟩ := h
  refine ⟨?_,linear_criteria e he hs hn hm p hp hk⟩
  let _ := linear_finite H
  have hb := (linear_size H).trans (Nat.pow_le_pow_left hs _)
  rw [hn,← pow_mul] at hb
  refine ⟨k,inferInstance,inferInstance,3,by decide,
    (Nat.card_le_card_of_surjective p hp).trans
      (hb.trans (Nat.pow_le_pow_right Nat.card_pos (hm.trans (by decide)))),
    p.comp e,?_⟩
  intro x hx
  apply mem_center_iff.mpr
  intro y
  apply he
  rw [map_mul,map_mul]
  exact mem_center_iff.mp (hk (MonoidHom.mem_ker.mpr hx)) (e y)

end LogRank.Exceptional

namespace LogRank

open Exceptional

variable {S : Type} [Group S]

theorem OctonionFactor.certificates (h : OctonionFactor S) :
    ContainsLinear S ∧ ManySeparated S ∧ FewDifferences S := by
  obtain ⟨F,_,_,h⟩ := h
  rcases h with h | h | h | h | ⟨σ,_,hσ,h⟩ | ⟨σ,_,hσ,h⟩
  · exact linear_certificates slToG2 slToG2_injective (m := 1) (by simp) oct_dim (by decide) h
  · exact linear_certificates slToF4 slToF4_injective (m := 1) (by simp) albert_dim (by decide) h
  · exact linear_certificates slToE6 slToE6_injective (m := 1) (by simp) albert_dim (by decide) h
  · exact linear_certificates slToE7 slToE7_injective (m := 1) (by simp) ft_dim (by decide) h
  · exact linear_certificates _ (slToTwistedE6_injective σ)
      (fixed_size σ hσ) albert_dim (by decide) h
  exact linear_certificates _ (slToTriality_injective σ)
    (fixed_size_three σ hσ) oct_dim (by decide) h

theorem OctonionFactor.structural (h : OctonionFactor S) : StructuralFactor S :=
  Or.inr (Or.inr (Or.inr (Or.inl h.certificates.1)))

end LogRank
