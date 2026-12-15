module
public import LogRank.PPTLinear.Midpoint

/-!
# Positive perturbations of a faithful reference state
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Linear
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open Filter Topology Limit

variable {J X : Type} [Fintype J] [Fintype X] [DecidableEq J] {H : Mat J} {τ : State J}

lemma shifted_psd (hh : H.IsHermitian) (r t : ℝ)
    (h : ∀ i, 0 ≤ r + t*hh.eigenvalues i) :
    (r • (1:Mat J) + t • H).PosSemidef := by
  let U : Mat J := hh.eigenvectorUnitary
  have hU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hh.eigenvectorUnitary
  have he : H = U * diagonal (fun i => (hh.eigenvalues i:ℂ)) * Uᴴ :=
    hh.spectral_theorem.trans (Unitary.conjStarAlgAut_apply _ _)
  have hD : (diagonal (fun i => ((r+t*hh.eigenvalues i:ℝ):ℂ))).PosSemidef :=
    PosSemidef.diagonal fun i => Complex.nonneg_iff.mpr ⟨h i,rfl⟩
  have hd : diagonal (fun i => ((r+t*hh.eigenvalues i:ℝ):ℂ)) =
      r • (1:Mat J) + t • diagonal (fun i => (hh.eigenvalues i:ℂ)) := by
    conv_rhs => rw [← diagonal_one]
    rw [← Matrix.diagonal_smul,← Matrix.diagonal_smul,diagonal_add]
    simp only [Pi.smul_apply,Complex.real_smul,Complex.ofReal_add,Complex.ofReal_mul,mul_one]
  have hp := hD.mul_mul_conjTranspose_same U
  rw [hd,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,Matrix.add_mul,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_one,hU,← he] at hp
  exact hp

lemma eventually_positive (ht : τ.A.PosDef) (hh : H.IsHermitian) :
    ∀ᶠ n in atTop, (τ.A + step n • H).PosDef := by
  have hs : ∀ᶠ k in atTop, ∀ i, 2*step k < ht.isHermitian.eigenvalues i := by
    refine eventually_all.mpr fun i => ?_
    have hl : Tendsto (fun k => 2*step k) atTop (𝓝 0) := by
      simpa only [mul_zero] using step_zero.const_mul 2
    exact hl.eventually_lt_const (ht.eigenvalues_pos i)
  obtain ⟨k,hk⟩ := hs.exists
  have hi := (PosDef.one (R:=ℂ) (n:=J)).smul (step_pos k)
  have hτ := shifted_psd ht.isHermitian (-(2*step k)) 1
    (fun i => by linarith only [hk i])
  have hl : ∀ᶠ n in atTop, ∀ i, 0 ≤ step k + step n * hh.eigenvalues i := by
    refine eventually_all.mpr fun i => ?_
    have ht' : Tendsto (fun n => step k + step n * hh.eigenvalues i) atTop
        (𝓝 (step k)) := by
      simpa only [zero_mul,add_zero] using
        (step_zero.mul_const (hh.eigenvalues i)).const_add (step k)
    exact ht'.eventually_const_le (step_pos k)
  filter_upwards [hl] with n hn
  have he := (hi.add_posSemidef hτ).add_posSemidef (shifted_psd hh _ _ hn)
  rw [one_smul,← add_assoc _ _ τ.A,← add_smul,show step k + -(2*step k) = -step k by ring,
    add_add_add_comm,← add_smul,neg_add_cancel,zero_smul,zero_add] at he
  exact he

theorem perturb_exists (ht : τ.A.PosDef) (hh : H.IsHermitian) (hz : H.trace = 0) :
    ∃ A : ℕ → State J, Perturb τ H A := by
  have htr (n : ℕ) : (τ.A + step n • H).trace = 1 := by simp [trace_add,trace_smul,hz,τ.tr]
  let A : ℕ → State J := fun n =>
    if h : (τ.A + step n • H).PosDef then ⟨_,h.posSemidef,htr n⟩ else τ
  refine ⟨A,?_⟩
  filter_upwards [eventually_positive ht hh] with n hn
  simp only [A,dite_eq_left hn,hn,and_self]

end LogRank.PPT.Linear
