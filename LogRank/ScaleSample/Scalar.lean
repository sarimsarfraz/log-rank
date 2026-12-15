module

public import LogRank.ScaleSample.Exponential

/-!
# Simultaneous averages of bounded scalar tests
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

namespace Sampling

variable {I J : Type} [Fintype I] [Fintype J] {S : ℝ} {s : ℕ}

def center (μ : Law I) (S : ℝ) (f : I → ℝ) (i : I) := (f i - μ.E f)/S^4

lemma center_abs (μ : Law I) {f : I → ℝ} (hS : 100 ≤ S)
    (hf : ∀ i, |f i| ≤ S) (i : I) : |center μ S f i| ≤ 2/S^3 := by
  have hs : 0 < S := by linarith
  have hh := (μ.abs_E_le f).trans (μ.E_le_of_forall_le fun j _ => hf j)
  have hu : |f i - μ.E f| ≤ 2*S := by
    exact (abs_sub _ _).trans ((add_le_add (hf i) hh).trans_eq (two_mul _).symm)
  rw [center,abs_div,abs_of_pos (by positivity : 0 < S^4)]
  refine (div_le_div_of_nonneg_right hu (by positivity)).trans_eq ?_
  field_simp

lemma center_mgf (μ : Law I) {f : I → ℝ} (hS : 100 ≤ S) (hf : ∀ i, |f i| ≤ S) :
    μ.E (fun i => exp (center μ S f i)) ≤ exp (1/(2*S^5)) := by
  have hs : 0 < S := by linarith
  refine quadratic μ (center μ S f) _ ?_ ?_ ?_
  · intro i
    refine (center_abs μ hS hf i).trans ?_
    rw [div_le_iff₀ (by positivity),one_mul]
    exact (show 2 ≤ S by linarith).trans (le_self_pow₀ (by linarith) (by decide))
  · intro i
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) (center_abs μ hS hf i) _).trans ?_
    field_simp
    linarith
  unfold center
  simp only [div_eq_mul_inv,Law.E_mul_right,Law.E_sub,Law.E_const,sub_self,zero_mul]

lemma average_of_center {μ : Law I} {f : I → ℝ} {a : Fin s → I} (hS : 100 ≤ S)
    (hs : 0 < (s:ℝ))
    (hc : (∑ l, center μ S f (a l)) ≤ s*(1/(2*S^5)) + s*(1/(2*S^5))) :
    (∑ l, f (a l))/(s:ℝ) ≤ μ.E f + 1/S := by
  have hp : 0 < S := by linarith
  have he : s*(1/(2*S^5)) + s*(1/(2*S^5)) = ((s:ℝ)*(1/S))/S^4 := by
    field_simp
    ring
  simp only [center,← sum_div,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,he] at hc
  have hh := (div_le_div_iff_of_pos_right (by positivity : 0 < S^4)).mp hc
  rw [div_le_iff₀ hs]
  linarith only [hh]

lemma scalar [Nonempty J] (μ : Law I) (g : J → I → ℝ)
    (hS : 100 ≤ S) (hs : S^32 ≤ (s:ℝ)) (hg : ∀ j i, |g j i| ≤ S)
    (hJ : log (Fintype.card J) ≤ S^10) :
    ∃ a : Fin s → I, (∀ l, 0 < μ (a l)) ∧
      ∀ j, (∑ l, g j (a l))/(s:ℝ) ≤ μ.E (g j) + 1/S := by
  have hp : 0 < S := by linarith
  have h₁ : 2 ≤ S := by linarith
  have h₂ := Fits.small h₁ (by norm_num : (0:ℝ) ≤ 2) h₁
  have hlog : log (Fintype.card J) ≤ s*(1/(2*S^5)) := by
    refine hJ.trans ?_
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    exact (((Fits.self h₁).pow 10).mul (h₂.mul ((Fits.self h₁).pow 5))).upper (by decide) |>.trans hs
  obtain ⟨a,ha,hh⟩ := sample_exp μ (fun j => center μ S (g j)) s
    (fun j => center_mgf μ hS (hg j))
  have hs' : 0 < (s:ℝ) := (by positivity : 0 < S^32).trans_le hs
  exact ⟨a,ha,fun j => average_of_center hS hs' ((hh j).trans (add_le_add le_rfl hlog))⟩

end Sampling
end LogRank.ScaleTransfer.Coord
