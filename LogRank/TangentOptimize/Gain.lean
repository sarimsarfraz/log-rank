module
public import LogRank.TangentOptimize.Restrict
public import LogRank.TangentOptimize.Selected

/-! Small variance improves the logarithmic penalty after one restriction. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


def credit (H : ℝ) := 1/(4*H^2)

variable {ρ w H β : ℝ} {v z : Z → ℝ}
  {P : Matrix Z V ℝ} {f : X → V → ℝ} {c : Z → ℝ}

lemma charge_gain (hρ : 0 < ρ) (hw : 2*ρ < w) (hbin : bin ρ β w v)
    (hz : vnorm z ≤ w/4) :
    charge H ρ z + credit H ≤ charge H ρ v := by
  have h : radial ρ z ≤ radial ρ v / 2 := by
    rw [radial,← vnorm_sq]
    nlinarith only [pow_le_pow_left₀ (by positivity) hw.le 2,
      pow_le_pow_left₀ (vnorm_nn _) hz 2,hbin.1,sq_nonneg w]
  have hp := radial_pos hρ v
  have hp' := radial_pos hρ z
  have hh := log_le_sub_one_of_pos (div_pos hp' hp)
  rw [log_div hp'.ne' hp.ne'] at hh
  have hc : radial ρ z / radial ρ v ≤ 1/2 := by rw [div_le_iff₀ hp]; linarith
  have he : credit H = (1/2)/(2*H^2) := by rw [credit,div_div]; ring
  rw [he,charge,charge,← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

omit [Fintype Z] in
lemma next_centered (μ : Law X) (P : Matrix Z V ℝ) (f : X → V → ℝ) (c : Z → ℝ)
    (hw : 0 < w) (x : X) :
    P *ᵥ f x - mean μ (fun z => P *ᵥ f z) =
    (2*w) • (nextField P c w f x - mean μ (nextField P c w f)) := by
  have he (x : X) : (2*w) • nextField P c w f x = P *ᵥ f x - c := by
    rw [nextField,smul_smul,mul_inv_cancel₀ (by positivity),one_smul]
  rw [smul_sub,he,mean,mean,Finset.smul_sum]
  simp only [smul_comm (2*w),he,smul_sub,sum_sub_distrib,← sum_smul,μ.total,one_smul]
  abel

lemma gain (hρ : 0 < ρ) (hw : 2*ρ < w) (hP : Op P 1) (hf : Bdd μ f H)
    (hbin : ∀ x, 0 < μ x → bin ρ β w (P *ᵥ f x-c))
    (hl : μ.E (fun x => vnorm (nextField P c w f x - mean μ (nextField P c w f))^2) < 1/400) :
    ∃ (ν : Law X) (c' : Z → ℝ), Change μ ν (log 2) ∧ vnorm c' ≤ H ∧
      ∀ x, 0 < ν x → charge H ρ (P *ᵥ f x-c') + credit H ≤ charge H ρ (P *ᵥ f x-c) := by
  have hw' : 0 < w := by linarith
  obtain ⟨ν,hν,h⟩ := markov (by norm_num : (0:ℝ) < (1/8)^2)
    (fun x => sq_nonneg _) (hl.le.trans (by norm_num))
  refine ⟨ν,mean μ (fun z => P *ᵥ f z),hν,
    (vnorm_mean _ _).trans (μ.E_le_of_forall_le fun x hx => op_one hP (hf _ hx)),
    fun x hx => charge_gain hρ hw (hbin x (hν.ac x hx)) ?_⟩
  rw [next_centered μ P f c hw',vnorm_scale,abs_of_pos (by positivity)]
  exact (mul_le_mul_of_nonneg_left (le_of_sq_le_sq (h x hx) (by norm_num))
    (by positivity : 0 ≤ 2*w)).trans_eq (by ring)

end LogRank.TangentOptimize
