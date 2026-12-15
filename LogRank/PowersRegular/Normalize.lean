module

public import LogRank.PowersRegular.Ratio

/-!
# The normalized ensemble
-/

@[expose] public section
noncomputable section
namespace LogRank.PowersRegular
open Entropy Entropy.Law PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X ι : Type} [Fintype X] [Fintype ι] [DecidableEq ι]
variable {a : X → ι → ℝ} {p₀ p q : Law X} {T F : Mat ι} {η β K : ℝ}

lemma normalized_test (v : ι → ℝ) (F : Mat ι) (hR : 0 < (Fintype.card ι:ℝ)) :
    quad F ((√(quad (1 : Mat ι) v))⁻¹ • v) =
      (quad F v / Fintype.card ι) / (quad (1 : Mat ι) v / Fintype.card ι) := by
  rw [div_div_div_cancel_right₀ hR.ne']
  have hh := quad_nonneg (F := (1:Mat ι)) PosSemidef.one v
  unfold quad at *
  rw [mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,
    ← mul_inv,Real.mul_self_sqrt hh,div_eq_inv_mul]

omit [DecidableEq ι] [Fintype X] in
lemma statistic_nonneg (T : Mat ι) (a : X → ι → ℝ) (hF : F.PosSemidef) (x : X) :
    0 ≤ statistic T a F x :=
  div_nonneg (quad_nonneg hF _) (Nat.cast_nonneg _)

omit [Fintype X] in
lemma statistic_le (T : Mat ι) (a : X → ι → ℝ) (hF : Contractive F) (x : X) :
    statistic T a F x ≤ statistic T a 1 x := by
  have h := quad_nonneg hF.2 (T *ᵥ a x)
  rw [quad_sub] at h
  exact div_le_div_of_nonneg_right (sub_nonneg.mp h) (Nat.cast_nonneg _)

theorem normalize (hop : Optimal p₀ p a η (K / Fintype.card ι)) (hη : 0 < η)
    (hK : 10^12 ≤ K) (hR : 0 < (Fintype.card ι:ℝ)) (hT : White T a p η)
    (hl : 2/5 ≤ p.E (statistic T a 1)) :
    ∃ e : Ensemble X ι, e.Isotropic 4 ∧ e.Cap 100 (10^8)⁻¹ K ∧
      ∀ x, ∃ b : ℝ, e.s x = b • (T *ᵥ a x) := by
  let g := statistic T a 1
  let μ := p.condition (keep g)
  have hk : 0 < K := by linarith only [hK]
  have hg : Moments p K g := hop.moments hη hk hR hT
    ⟨PosSemidef.one,by rw [sub_self]; exact PosSemidef.zero⟩
  have hp := retained hK hg hl
  have hkeep (x) (hx : 0 < μ x) : 1/3 ≤ g x :=
    ((condition_pos_iff _ _ (by linarith only [hp] : 0 < p.prob (keep g)) x).mp hx).2
  let s := fun x => (√(score T a 1 x))⁻¹ • T *ᵥ a x
  have ht (F : Mat ι) (x : X) : quad F (s x) = statistic T a F x / g x :=
    normalized_test _ F hR
  have hs (x) (hx : 0 < μ x) : s x ⬝ᵥ s x = 1 := by
    have hn : g x ≠ 0 := by linarith only [hkeep x hx]
    rw [← quad_one,ht]
    exact div_self hn
  let e : Ensemble X ι := ⟨μ,s,hs⟩
  have he (F : Mat ι) : e.test F = fun x => statistic T a F x / g x :=
    funext (ht F)
  refine ⟨e,?_,?_,fun x => ⟨_,rfl⟩⟩
  · intro F hF
    have hn := statistic_nonneg T a hF
    rw [he]
    calc
      _ ≤ 3 * μ.E (statistic T a F) := by
        rw [← E_mul_left]
        refine μ.E_mono fun x hx => ?_
        have h₁ := hkeep x hx
        rw [div_le_iff₀ (by linarith only [h₁] : 0 < g x)]
        linarith only [mul_le_mul_of_nonneg_left h₁ (hn x)]
      _ ≤ 3 * (4/3 * p.E (statistic T a F)) :=
        mul_le_mul_of_nonneg_left (retained_mean hp hn) (by norm_num)
      _ ≤ _ := by
        rw [mean_statistic]
        field_simp
        linarith only [hT.iso hη hF]
  intro F hF h hh
  rw [he]
  exact ratio_cap hK (hop.moments hη hk hR hT hF) hg hl
    (statistic_nonneg T a hF.1) (statistic_le T a hF) hh

end LogRank.PowersRegular
