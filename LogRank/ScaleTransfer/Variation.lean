module

public import LogRank.ScaleTransfer.Series
public import LogRank.ScaleTransfer.Tensor
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Polar derivatives and their extremal inequalities
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open Filter Topology

variable {H I : Type} [Fintype H] [Fintype I]

def curve (y h g : H → ℂ) (t : ℝ) :=
  y + (t:ℂ) • h + (t:ℂ)^2 • g

def form (v : I → H → ℂ) (c : I → ℂ) (n : ℕ) (y : H → ℂ) :=
  ∑ i, c i * (v i ⬝ᵥ y)^(n+2)

def slope (v : I → H → ℂ) (c : I → ℂ) (n : ℕ) (y : H → ℂ) :=
  mix (fun i => c i * (v i ⬝ᵥ y)^(n+1)) v

def bend (v : I → H → ℂ) (c : I → ℂ) (n : ℕ) (y : H → ℂ) :=
  mix (fun i => c i * (v i ⬝ᵥ y)^n) (fun i => pair (v i) (v i))

lemma scale_phase (z : ℂ) : ∃ a : ℂ, ‖a‖ = 1 ∧ a*z = (‖z‖:ℂ) := by
  by_cases hz : z = 0
  · exact ⟨1,norm_one,by simp [hz]⟩
  refine ⟨(‖z‖:ℂ)/z,?_,div_mul_cancel₀ _ hz⟩
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr hz)]

lemma sq_phase (z : ℂ) : ∃ a : ℂ, ‖a‖ = 1 ∧ a^2*z = (‖z‖:ℂ) := by
  obtain ⟨b,hb,he⟩ := scale_phase z
  obtain ⟨a,ha⟩ : ∃ a : ℂ, a^2 = b := ⟨_,Complex.cpow_nat_inv_pow b two_ne_zero⟩
  refine ⟨a,?_,by rw [ha,he]⟩
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [← norm_pow,ha,hb,one_pow]

variable (v : I → H → ℂ) (c : I → ℂ) (n : ℕ) (y : H → ℂ)

lemma slope_y : slope v c n y ⬝ᵥ y = form v c n y := by
  simp only [slope,form,mix_dot]
  exact sum_congr rfl fun _ _ => by rw [mul_assoc,← pow_succ]

lemma bend_y (h : H → ℂ) :
    pair y h ⬝ᵥ bend v c n y = slope v c n y ⬝ᵥ h := by
  simp only [bend,slope,dot_mix,mix_dot,dot_pair,pow_succ]
  refine sum_congr rfl fun i _ => ?_
  rw [dotProduct_comm y, dotProduct_comm h]
  ring

lemma bend_symm (h k : H → ℂ) :
    pair h k ⬝ᵥ bend v c n y = pair k h ⬝ᵥ bend v c n y := by
  simp only [bend,dot_mix,dot_pair]
  exact sum_congr rfl fun _ _ => by ring

lemma form_curve (h g : H → ℂ) :
    Expansion (fun t => form v c n (curve y h g t)) (form v c n y)
      (((n+2:ℝ):ℂ) * (slope v c n y ⬝ᵥ h))
      (((n+2:ℝ):ℂ) * (slope v c n y ⬝ᵥ g) +
        (((n+2:ℝ)*(n+1)/2:ℝ):ℂ) * (pair h h ⬝ᵥ bend v c n y)) := by
  have ht := Expansion.sum univ _ _ _ _ (fun i =>
    Expansion.scale (c i) (Expansion.pow (v i ⬝ᵥ y) (v i ⬝ᵥ h) (v i ⬝ᵥ g) n))
  simp only [form,curve,dotProduct_add,dotProduct_smul,smul_eq_mul,slope,bend,
    mix_dot,dot_mix,dot_pair,Finset.mul_sum, ← sum_add_distrib]
  convert ht using 1
  · exact sum_congr rfl fun i _ => by push_cast; ring
  refine sum_congr rfl fun i _ => ?_
  rw [dotProduct_comm h]
  push_cast
  ring

lemma first_variation (h g : H → ℂ)
    (hmax : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (form v c n (curve y h g t)).re ≤ (form v c n y).re) :
    (slope v c n y ⬝ᵥ h).re ≤ 0 := by
  have he := (form_curve v c n y h g).first hmax
  rw [Complex.re_ofReal_mul] at he
  exact nonpos_of_mul_nonpos_right he (by positivity)

lemma second_variation (h g : H → ℂ) (ht : slope v c n y ⬝ᵥ h = 0)
    (hmax : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (form v c n (curve y h g t)).re ≤ (form v c n y).re) :
    (n+1 : ℝ) * (pair h h ⬝ᵥ bend v c n y).re ≤ -2 * (slope v c n y ⬝ᵥ g).re := by
  have he := (form_curve v c n y h g).second (by rw [ht,mul_zero,Complex.zero_re]) hmax
  rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at he
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<n+2)
  linarith only [he]

end LogRank.ScaleTransfer.Coord
