module

public import LogRank.TangentBalance.Spec
public import LogRank.TangentAlgebra.Tensor
public import LogRank.ScaleModel.Trim

/-!
# Stability of the initial pairing and smallness of the fixed second moment
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentBalance
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra ScaleTransfer TangentAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

open ScaleModel (Op)
variable {X Y V : Type} [Fintype X] [Fintype Y] [Fintype V]
  {p μ : Law Y} {ν ρ : Law X} {s : Y → V → ℝ} {t : X → V → ℝ}
  {b L : ℝ} {Θ : Mat V} {M : Matrix Y X ℝ}

/-- Values off the support may be discarded before any further changes of law. -/
def restrict (p : Law Y) (s : Y → V → ℝ) (y : Y) : V → ℝ :=
  if 0 < p y then s y else 0

lemma restrict_bound (h : Matched p s Θ b) (y : Y) : vnorm (restrict p s y) ≤ 2 := by
  unfold restrict
  split
  · exact h.bound y ‹_›
  simp

lemma restrict_match (h : Matched p s Θ b) : Matched p (restrict p s) Θ b := by
  refine ⟨fun y _ => restrict_bound h y,fun ρ hρ => ?_⟩
  have he : sample ρ (restrict p s) = sample ρ s := by
    ext y i
    rcases (ρ.nn y).eq_or_lt with he|he
    · simp [sample,← he]
    simp [sample,restrict,hρ.ac y he]
  rw [← sample_gram,he,sample_gram]
  exact h.close ρ hρ

lemma restrict_represents (h : Represents M p ν L s t) :
    Represents M p ν L (restrict p s) (restrict ν t) := by
  intro y x hy hx
  simpa only [restrict,ite_eq_left hy,ite_eq_left hx] using h y x hy hx

lemma trace_bound (μ : Law Y) (hs : ∀ y, vnorm (s y) ≤ 2) : (second μ s).trace ≤ 4 := by
  rw [← sample_gram,← hs2_tr,sample_sq]
  refine μ.E_le_of_forall_le fun y _ => ?_
  exact (pow_le_pow_left₀ (vnorm_nn _) (hs y) 2).trans_eq (by norm_num)

lemma mass_bound (μ : Law Y) (hs : ∀ y, vnorm (s y) ≤ 2) : fnorm (doubleSample μ s) ≤ 9 := by
  rw [doubleSample,fnorm_iff (by norm_num),sample_sq]
  refine μ.E_le_of_forall_le fun y _ => ?_
  rw [vnorm_prod,← sq]
  exact (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (vnorm_nn _) (hs y) 2) 2).trans
    (by norm_num)

lemma closeness (hs : Matched p s Θ b) (ht : Matched ν t Θ b)
    (hμ : Change p μ b) (hρ : Change ν ρ b) :
    nuclear (second μ s - second ρ t) ≤ 16 / b := by
  rw [show second μ s - second ρ t = second μ s - Θ + (Θ - second ρ t) by abel]
  apply (ScaleNuclear.triangle _ _).trans
  rw [ScaleNuclear.sub_comm Θ]
  exact (add_le_add (hs.close μ hμ) (ht.close ρ hρ)).trans_eq (by ring)

lemma first_lower [DecidableEq V] (hΘ : Θ.PosSemidef) (hT : Θ.trace = 1)
    (hs : Matched p s Θ b) (ht : Matched ν t Θ b) (hb : 288 ≤ b)
    (hμ : Change p μ b) (hρ : Change ν ρ b) :
    1/2 ≤ nuclear (sample ρ t * thetaRoot μ s) := by
  let A := root hΘ
  have ha : Aᵀ * A = Θ := root_gram _
  have he : hs2 A = 1 := by rw [hs2_tr,ha,hT]
  have hε : 8/b ≤ (1/6:ℝ)^2 := (div_le_iff₀ (by linarith : 0 < b)).mpr (by linarith)
  have h₁ : nuclear (Aᵀ * A - (sample ρ t)ᵀ * sample ρ t) ≤ (1/6:ℝ)^2 := by
    rw [ha,sample_gram,ScaleNuclear.sub_comm]
    exact (ht.close ρ hρ).trans hε
  have h₂ : nuclear (Aᵀ * A - (thetaRoot μ s)ᵀ * thetaRoot μ s) ≤ (1/6:ℝ)^2 := by
    rw [ha,thetaRoot_gram,ScaleNuclear.sub_comm]
    exact (hs.close μ hμ).trans hε
  have h := (abs_le.mp (ScaleNuclear.pairing (by norm_num) (by norm_num)
    he.le he.le h₁ h₂)).2
  rw [psd_eq (cogram_psd A),← hs2_trace,he,thetaRoot,root_symm] at h
  unfold thetaRoot
  linarith

lemma square_pair (hm : ∀ y x, (M y x)^2 = 1) (h : Represents M μ ν L s t)
    (hL : 1 ≤ L) (y : Y) (x : X) (hy : 0 < μ y) (hx : 0 < ν x) :
    (s y ⬝ᵥ t x)^2 = 1/L^2 := by
  have e := hm y x
  rw [h y x hy hx,mul_pow] at e
  exact (eq_div_iff (pow_ne_zero 2 (by linarith : L ≠ 0))).mpr
    ((mul_comm _ _).trans e)

lemma paired_moment (hm : ∀ y x, (M y x)^2 = 1) (h : Represents M μ ν L s t)
    (hL : 1 ≤ L) : (second μ s * second ν t).trace = 1/L^2 := by
  rw [trace_mul_comm,← trace_second]
  refine (μ.E_congr fun y hy => ?_).trans (μ.E_const _)
  rw [quad_second]
  exact (ν.E_congr fun x hx => square_pair hm h hL y x hy hx).trans (ν.E_const _)

/-- Testing the difference of the two second moments by the fixed second moment
avoids a separate perturbation estimate for the original balanced factorization. -/
lemma moment_small (hm : ∀ y x, (M y x)^2 = 1) (h : Represents M μ ν L s t)
    (hL : 1 ≤ L) (hb : 0 < b) (hl : b < 64 * L^2)
    (hs : ∀ y, vnorm (s y) ≤ 2) (hc : nuclear (second μ s - second ν t) ≤ 16/b) :
    hs2 (second μ s) ≤ 128/b := by
  have hf : fnorm (sample μ s) ≤ 2 := by
    rw [fnorm_iff (by norm_num),hs2_tr,sample_gram]
    exact (trace_bound μ hs).trans_eq (by norm_num)
  have ho := (Op.frob (sample μ s)).mono hf
  have ho' : Op (second μ s) 4 := by
    simpa only [sample_gram,show (2:ℝ)*2 = 4 by norm_num] using ho.transpose.comp ho
  have he := op_dual ho' (by norm_num) (second μ s - second ν t)
  rw [ip,symm_of_psd (second_psd μ s),Matrix.mul_sub,trace_sub,paired_moment hm h hL] at he
  have hi : 1/L^2 ≤ 64/b := by
    have : 0 < L := by linarith
    field_simp
    linarith
  rw [hs2_tr,symm_of_psd (second_psd μ s),show 128/b = 4*(16/b)+64/b by ring]
  linarith only [he,hi,hc]

end LogRank.TangentBalance
