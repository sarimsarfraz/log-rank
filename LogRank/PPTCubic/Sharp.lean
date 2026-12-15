module
public import LogRank.PPTCubic.Real

/-!
# The Walsh variance constant is the largest nonzero pair multiplicity
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Cubic
open Packing Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {I Y A : Type} [Fintype I] [Fintype Y] [Zero A]
  {v : Y → I → ℝ} {μ : Law Y} {κ : ℝ}

lemma variance_of_operator (h : Op (centered (fourth μ v)) κ) (hi : Isotropic μ v)
    (hk : 0 ≤ κ) : VarianceBound μ v κ := by
  have he : Bounded ((feature μ v)ᴴ * feature μ v) κ := by rw [feature_gram hi]; exact h
  intro a
  have hh := he.factor hk (realVec a)
  simp only [feature_value,realVec,Complex.ofReal_re,Complex.ofReal_im,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,sq_sqrt hk] at hh
  have h₀ (y) : centeredQuad v (fun _ => 0) y = 0 := by simp [centeredQuad]
  simpa only [Law.E,h₀,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,
    add_zero] using hh

lemma collision_lower {g : I → A} (hk : 0 ≤ κ) (h : Op (collision g) κ)
    (a : A) (ha : a ≠ 0) : ((univ.filter fun i => g i = a).card:ℝ) ≤ κ := by
  let V := univ.filter fun i => g i = a
  let v (i : I) : ℂ := if g i = a then 1 else 0
  have he (i : I) : (collision g *ᵥ v) i = (V.card:ℂ) * v i := by
    simp only [collision,Matrix.mulVec,dotProduct,Matrix.of_apply,ite_mul,one_mul,zero_mul,
      ← sum_filter,filter_mem_eq_inter,univ_inter]
    by_cases hi : g i = a
    · have hf : fiber g i = V := by simp [fiber,V,hi,ha]
      rw [hf]
      have hs : ∑ j ∈ V, v j = ∑ _j ∈ V, (1:ℂ) :=
        sum_congr rfl fun j hj => ite_eq_left (mem_filter.mp hj).2
      rw [hs,show v i = 1 by simp [v,hi]]
      simp
    · have hs : ∑ j ∈ fiber g i, v j = 0 := by
        apply sum_eq_zero
        intro j hj
        exact ite_eq_right (fun e => hi ((mem_filter.mp hj).2.2.symm.trans e))
      rw [hs,show v i = 0 by simp [v,hi],mul_zero]
  have hs : ∑ i, ‖v i‖^2 = (V.card:ℝ) := by
    simp only [v,apply_ite norm,norm_one,norm_zero,ite_pow,one_pow,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  have hh := h v
  simp only [he,norm_mul,Complex.norm_natCast,mul_pow,← Finset.mul_sum,hs] at hh
  change (V.card:ℝ) ≤ κ
  rcases (Nat.cast_nonneg V.card : (0:ℝ) ≤ V.card).eq_or_lt with hz|hz
  · rwa [← hz]
  exact le_of_sq_le_sq (le_of_mul_le_mul_right hh hz) hk

theorem walsh_variance {G : Type} [AddCommGroup G] [Fintype G] (hG : ∀ x : G, x+x=0)
    (f : G → Bool) (hk : 0 ≤ κ) :
    VarianceBound (equiprobable G) (columns f) κ ↔
      ∀ g, g ≠ 0 → (multiplicity f g:ℝ) ≤ κ := by
  have hi := column_frame hG f
  constructor
  · intro hv
    have hh := hv.operator hi hk
    rw [centered_walsh hG] at hh
    exact collision_lower hk hh
  intro hm
  apply variance_of_operator _ hi hk
  rw [centered_walsh hG]
  exact collision_op hk hm

end LogRank.PPT.Cubic
