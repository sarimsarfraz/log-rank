module
public import LogRank.TangentClip.Main
public import LogRank.TangentFront.Metric
public import LogRank.TangentBudget.Bridge

/-! Sending half of the weighted field into the reusable test search. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentRun
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open CubePower ScaleNuclear TangentAlgebra TangentSeed TangentFock TangentSpan TangentQuantum TangentArray TangentBudget ScaleTransfer
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X U V W I J Y : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype W]
    [Fintype I] [Fintype J] [Fintype Y]
    {μ ν ρ η : Law X} {p : Plan} {K C₀ C r s a d : ℝ} {D L₀ L B H J' l j : ℕ}

variable {F : X → Matrix I V ℝ} (t : Storage μ (fun x => coords (F x)) d)

lemma decode_half (x : X) (hx : 0 < μ x) :
    coords (F x) = (2:ℝ) • (t.A *ᵥ t.unitField 2 x) := by
  rw [Storage.unitField,Storage.read,mulVec_smul,t.recovers x hx,smul_smul,
    mul_inv_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_smul]

lemma norm_half (x : X) (hx : 0 < μ x) :
    fnorm (F x)^2 = 4 * vnorm (t.unitField 2 x)^2 := by
  rw [← coords_norm,decode_half t x hx,vnorm_scale,t.norm,abs_of_pos (by norm_num : (0:ℝ) < 2),
    mul_pow]
  norm_num

lemma mean_half :
    mean μ (fun x => coords (F x)) = (2:ℝ) • (t.A *ᵥ mean μ (t.unitField 2)) := by
  rw [mean,mean,mulVec_sum,smul_sum]
  apply sum_congr rfl
  intro x _
  rcases (μ.nn x).eq_or_lt with h|h
  · rw [← h,zero_smul,zero_smul,mulVec_zero,smul_zero]
  rw [decode_half t x h,mulVec_smul,smul_comm]

lemma centered_half (x : X) (hx : 0 < μ x) :
    fnorm (center μ F x)^2 =
      4 * vnorm (t.unitField 2 x - mean μ (t.unitField 2))^2 := by
  rw [← coords_norm,coords_center,mean_half t,decode_half t x hx,← smul_sub,← mulVec_sub,
    vnorm_scale,t.norm,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_pow]
  norm_num

lemma average_half (he : μ.E (fun x => fnorm (F x)^2) ≤ 1) :
    μ.E (fun x => vnorm (t.unitField 2 x)^2) ≤ 1/4 := by
  rw [μ.E_congr (norm_half t),Law.E_mul_left] at he
  linarith only [he]

lemma variance_half {δ : ℝ} (hd : 0 ≤ δ) (ha : 8*δ ≤ a)
    (he : a^2/4 < μ.E (fun x => fnorm (center μ F x)^2)) :
    4*δ^2 ≤ μ.E (fun x => vnorm (t.unitField 2 x - mean μ (t.unitField 2))^2) := by
  rw [μ.E_congr (centered_half t),Law.E_mul_left] at he
  linarith only [he,pow_le_pow_left₀ (by positivity : 0 ≤ 8*δ) ha 2]

lemma observe_half {f : X → J → ℝ} (ho : Observable μ f (8*p.H) (fun x => coords (F x))) :
    Observable μ f (4*p.H) (t.unitField 2) := by
  obtain ⟨M,hm,he⟩ := ho
  have hg := ((Op.of_small t.small.transpose).on_left hm).scale (by norm_num : (0:ℝ) ≤ 2⁻¹)
  rw [show (2:ℝ)⁻¹ * (8*p.H) = 4*p.H by ring] at hg
  refine ⟨_,hg,fun x hx => ?_⟩
  rw [smul_mulVec,← mulVec_mulVec,he x hx]
  rfl

end LogRank.TangentRun
