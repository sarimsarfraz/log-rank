module

public import LogRank.TangentBudget.Margins
public import LogRank.TangentShift.Recenter

/-!
# Concentration of a fixed linear image after restricting the law
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentBudget
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra TangentAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

open ScaleTransfer ScaleModel

variable {X V U : Type} [Fintype X] [Fintype V] [Fintype U]
  {μ ν : Law X} {f : X → V → ℝ} {y : X → U → ℝ} {g : X → ℝ}
  {p : Plan} {K C₀ C r a R : ℝ} {D L₀ L B U' J : ℕ}

/-- A second moment at most one quarter suffices for the restriction itself.
The moment and mean after restriction will be controlled by concentration. -/
lemma restrict_unit (he : μ.E (fun x => vnorm (y x)^2) ≤ 1/4) :
    ∃ ν, Change μ ν 1 ∧ Bdd ν y 1 := by
  have h : -1+(1/2:ℝ) ≤ μ.E (fun x => -(vnorm (y x)^2)) := by
    rw [Law.E_neg]
    linarith
  obtain ⟨ν,hs,ht⟩ := Shift.of_gap μ _ (by norm_num : (0:ℝ) < 1/2)
    (by norm_num : (0:ℝ) < 1) h (fun x _ => by linarith [sq_nonneg (vnorm (y x))])
  have hb : log ((1:ℝ)/(1/2)) ≤ 1 := by
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1/(1/2))]
  exact ⟨ν,hs.mono hb,fun x hx => le_of_sq_le_sq (by linarith only [ht x hx]) zero_le_one⟩

lemma image_linear (hm : Mixed μ K r f (fun _ (_ : Unit) => 1))
    (ho : Observable μ f R y) (hp : 0 < R) (hr : R^2*K^a ≤ K^r) :
    Mixed μ K a y (fun _ (_ : Unit) => 1) := by
  obtain ⟨A,hA,he⟩ := ho
  intro B hB
  have ht := hA.transpose.on_right (Op.of_small hB)
  have h' := (ht.scale (inv_nonneg.mpr hp.le)).mono (inv_mul_cancel₀ hp.ne').le
  apply scaled_tails (hm _ h'.small) hp hr
  intro x hx
  rw [smul_mulVec,dotProduct_smul,smul_eq_mul,mul_inv_cancel_left₀ hp.ne',
    ← mulVec_mulVec,mv_dot Aᵀ,transpose_transpose,he x hx]

namespace Checks

variable (q : Checks p K C₀ C D L₀ L B U' J)
include q

lemma half_margin (hk : 2 ≤ K) : 10^4 ≤ K^(p.σ/2) := by
  have h := (div_le_iff₀ q.σ_pos).mp q.log_gap
  rw [rpow_def_of_pos (by linarith : 0 < K)]
  exact le_trans (by linarith) (add_one_le_exp _)

lemma recenter (hk : 2 ≤ K) (hn : Change μ ν 1) (h : Tails μ K (r-p.σ/2) g) :
    Tails ν K (r-p.σ) g := by
  have hr : 10^4*(1:ℝ)^2*K^(r-p.σ) ≤ K^(r-p.σ/2) := by
    rw [one_pow,mul_one,show r-p.σ/2 = p.σ/2+(r-p.σ) by ring,rpow_add
      (by linarith : 0 < K)]
    exact mul_le_mul_of_nonneg_right (q.half_margin hk) (by positivity)
  apply TangentShift.recenter (by linarith : 0 < K) zero_lt_one hr h h hn
  intro x y _ _
  rw [one_mul]
  exact le_add_of_nonneg_right (abs_nonneg _)

lemma image_bounds (hk : 2 ≤ K) (hs : Scalar μ K r f)
    (hm : Mixed μ K r f (fun _ (_ : Unit) => 1)) (ho : Observable μ f (4*p.H) y) :
    Scalar μ K (r-p.σ/2) y ∧ Mixed μ K (r-p.σ/2) y (fun _ (_ : Unit) => 1) := by
  have hh := q.H_pos
  have h₁ : (4*p.H)^2 ≤ (8*p.H)^4 :=
    (pow_le_pow_left₀ (by positivity) (by linarith : 4*p.H ≤ 8*p.H) 2).trans
      (pow_le_pow_right₀ (by linarith [q.H_ge]) (by norm_num))
  have h₂ : (4*p.H)^4 ≤ (8*p.H)^4 := by gcongr; norm_num
  have h₀ := (rpow_pos_of_pos (by linarith : 0 < K) (r-p.σ/2)).le
  exact ⟨ho.mixed ho hs (by positivity)
      ((mul_le_mul_of_nonneg_right h₂ h₀).trans (q.rescale _)),
    image_linear hm ho (by positivity) ((mul_le_mul_of_nonneg_right h₁ h₀).trans (q.rescale _))⟩

lemma mean_shift (hk : 2 ≤ K) (hr : 0.12 ≤ r) (hn : Change μ ν 1)
    (h : Tails μ K (r-p.σ/2) g) :
    |ν.E g - μ.E g| ≤ K^(-p.σ/3) := by
  have hp : 0 < K := by linarith
  have h₁ := ν.abs_E_le (fun x => g x - μ.E g)
  rw [Law.E_sub,Law.E_const] at h₁
  refine h₁.trans ((TangentShift.mean_dev hp h hn).trans ?_)
  rw [div_le_iff₀ (by positivity),sqrt_eq_rpow,← rpow_mul hp.le,
    ← rpow_add hp]
  exact le_trans (by linarith only [q.half_margin hk] : 8 ≤ K^(p.σ/2))
    (rpow_le_rpow_of_exponent_le (by linarith) (by linarith only [hr,q.sigma_small]))

end Checks

end LogRank.TangentBudget
