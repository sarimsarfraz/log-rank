module
public import LogRank.ScaleBridge.Samples

/-! Two perturbation inequalities for a joint approximation of a field and its square. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleBridge
open ScaleBalance ScaleNuclear ScaleTransfer ScaleAlgebra Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X Y V W : Type} [Fintype X] [Fintype Y] [Fintype V] [Fintype W]
  {p p₀ ρ : Law X} {q q₀ : Law Y} {M : Matrix X Y ℝ}
  {K L R b : ℝ} {s : X → V → ℝ} {t : Y → V → ℝ}
  {α C δ γ : ℝ} {n : ℕ} {Θ : Mat V}

variable {Z : Type} [Fintype Z] {ν : Law Y}

theorem lower (hΘ : Θ.PosSemidef) (hT : Θ.trace = 1)
    (hs : Matched p s Θ b) (ht : Matched q t Θ b)
    (hρ : Change p ρ b) (hν : Change q ν b)
    {A : Matrix W V ℝ} {B : Matrix Z V ℝ}
    (ha : nuclear (second ρ (half s) - Aᵀ * A) ≤ γ^2)
    (hb : nuclear (second ν (half t) - Bᵀ * B) ≤ γ^2)
    (hg : 0 ≤ γ) (hg' : 2*γ ≤ 1) (he : 1/b ≤ γ^2) :
    1/4 - 6*γ ≤ nuclear (A * Bᵀ) := by
  have hp : ((1/4:ℝ) • Θ).PosSemidef := hΘ.smul (by norm_num)
  let U := root hp
  have hU : Uᵀ * U = (1/4:ℝ) • Θ := root_gram hp
  have hv : hs2 U = 1/4 := by rw [hs2_tr,hU,trace_smul,smul_eq_mul,hT,mul_one]
  have hu : hs2 U ≤ 1 := by linarith
  have hd : 2/b + γ^2 ≤ (2*γ)^2 := by
    rw [show (2:ℝ)/b = 2*(1/b) by ring]
    nlinarith
  have h₁ : nuclear (Uᵀ * U - Aᵀ * A) ≤ (2*γ)^2 := by
    rw [hU]
    exact (close_half hs hρ ha).trans hd
  have h₂ : nuclear (Uᵀ * U - Bᵀ * B) ≤ (2*γ)^2 := by
    rw [hU]
    exact (close_half ht hν hb).trans hd
  have h := (abs_le.mp (pairing (by positivity) hg' hu hu h₁ h₂)).2
  rw [psd_eq (cogram_psd U),← hs2_trace,hv] at h
  linarith

theorem upper (hr : Represents M p q L s t) (hm : ∀ x y, (M x y)^2 = 1)
    (hl : 1 ≤ L) (hL : b < 64 * L^2) (hpos : 0 < b)
    (hs : Matched p s Θ b) (ht : Matched q t Θ b)
    (hρ : Change p ρ b) (hν : Change q ν b)
    {A : Matrix W (V × V) ℝ} {B : Matrix Z (V × V) ℝ}
    (ha : nuclear (second ρ (doubled s) - Aᵀ * A) ≤ γ^2)
    (hb : nuclear (second ν (doubled t) - Bᵀ * B) ≤ γ^2)
    (hg : 0 ≤ γ) (hg' : γ ≤ 1) (he : 1/b ≤ γ^2) :
    nuclear (A * Bᵀ) ≤ 7*γ := by
  have h₁ := doubled_mass hs hρ.ac
  have h₂ := doubled_mass ht hν.ac
  rw [← sample_gram] at ha hb
  have h := (abs_le.mp (pairing hg hg' h₁ h₂ ha hb)).1
  have hh := doubled_bound (hr.ac hρ.ac hν.ac) hm hl
  have h₃ : 1 / (16*L^2) ≤ 4*(1/b) := by
    have h₀ : 0 < L := by linarith
    field_simp
    linarith
  nlinarith only [h,hh,h₃,he,mul_le_of_le_one_right hg hg']

end LogRank.ScaleBridge
