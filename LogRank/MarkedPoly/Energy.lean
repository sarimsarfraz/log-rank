module

public import LogRank.MarkedPoly.Spec

/-!
# Uniform second moments and replacement of square roots
-/

@[expose] public section
noncomputable section
namespace LogRank.MarkedPoly
open Entropy Entropy.Law GroupEntropy CharacterMonoid CharacterMonoid.Key MonoidTest Finset Real
open scoped Classical ComplexConjugate InnerProductSpace Matrix

variable {Δ R H : Type} [Fintype Δ] [Nonempty Δ]

theorem energy_smul (z : ℝ) (f : Δ → ℂ) :
    energy ((z:ℂ) • f) = z^2 * energy f := by
  simp only [energy,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,E_mul_left]

theorem energy_root {z : ℝ} (hz : 0 ≤ z) (f : Δ → ℂ) :
    energy ((√z:ℂ) • f) = z * energy f := by
  rw [energy_smul,Real.sq_sqrt hz]

theorem energy_compare (f g : Δ → ℂ) :
    energy f ≤ 2 * energy g + 2 * energy (f - g) := by
  rw [energy,energy,energy,← E_mul_left,← E_mul_left,← E_add]
  refine E_mono _ fun x _ => ?_
  rw [Pi.sub_apply]
  nlinarith only [sq_nonneg (‖f x - g x‖ - ‖g x‖),
    pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_sub_add (f x) (g x)) 2]

theorem energy_diff (f g : Δ → ℂ) :
    energy (f - g) ≤ 2 * energy f + 2 * energy g := by
  rw [energy,energy,energy,← E_mul_left,← E_mul_left,← E_add]
  refine E_mono _ fun x _ => ?_
  rw [Pi.sub_apply]
  nlinarith only [sq_nonneg (‖f x‖ - ‖g x‖),
    pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (f x) (g x)) 2]

theorem energy_sum (s : Finset R) (f : R → Δ → ℂ) :
    energy (∑ i ∈ s, f i) ≤ s.card * ∑ i ∈ s, energy (f i) := by
  simp only [energy,Finset.sum_apply]
  rw [← E_sum_finset,← E_mul_left]
  refine E_mono _ fun x _ => ?_
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] using
    (sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => ‖f i x‖))

omit [Nonempty Δ] in
theorem ip_sum_left (s : Finset R) (f : R → Δ → ℂ) (g : Δ → ℂ) :
    ip (∑ i ∈ s, f i) g = ∑ i ∈ s, ip (f i) g := by
  rw [← ip_symm,ip_sum,map_sum]
  exact sum_congr rfl fun i _ => ip_symm _ _

omit [Nonempty Δ] in
theorem ip_smul_left (f g : Δ → ℂ) (z : ℂ) :
    ip (z • f) g = conj z * ip f g := by
  rw [← ip_symm,ip_smul,map_mul,ip_symm]

theorem energy_orthogonal (s : Finset R) (f : R → Δ → ℂ)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ip (f i) (f j) = 0) :
    energy (∑ i ∈ s, f i) = ∑ i ∈ s, energy (f i) := by
  apply Complex.ofReal_injective
  rw [← ip_self,ip_sum_left,Complex.ofReal_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [ip_sum,sum_eq_single_of_mem i hi (fun j hj hn => ho i hi j hj hn.symm),ip_self]

theorem energy_fibers [Fintype H] [DecidableEq H] (s : Finset R) (k : R → H)
    (f : R → Δ → ℂ) (ho : ∀ i ∈ s, ∀ j ∈ s, k i ≠ k j → ip (f i) (f j) = 0) :
    energy (∑ i ∈ s, f i) = ∑ h, energy (∑ i ∈ s with k i = h, f i) := by
  rw [← sum_fiberwise s k]
  refine energy_orthogonal _ _ fun h _ h' _ hne => ?_
  rw [ip_sum_left]
  refine sum_eq_zero fun i hi => ?_
  rw [ip_sum]
  refine sum_eq_zero fun j hj => ho i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 ?_
  rwa [(mem_filter.mp hi).2,(mem_filter.mp hj).2]

theorem sqrt_diff_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (√a - √b)^2 ≤ |a - b| := by
  have h {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (he : x ≤ y) :
      (√x - √y)^2 ≤ y-x := by
    nlinarith only [mul_le_mul_of_nonneg_left (sqrt_le_sqrt he) (sqrt_nonneg x),
      sq_sqrt hx,sq_sqrt hy]
  rcases le_total a b with h'|h'
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h')]
    exact h ha hb h'
  rw [abs_of_nonneg (sub_nonneg.mpr h'),← neg_sq,neg_sub]
  exact h hb ha h'

theorem energy_replace (s : Finset R) (f : R → Δ → ℂ) (p q : R → ℝ)
    {C T : ℝ} (hT : (s.card:ℝ) ≤ T) (hf : ∀ i ∈ s, energy (f i) ≤ C)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i) :
    energy (∑ i ∈ s, (√(p i):ℂ) • f i) ≤
      2 * energy (∑ i ∈ s, (√(q i):ℂ) • f i) + 2 * T * C * ∑ i ∈ s, |p i - q i| := by
  refine (energy_compare _ _).trans (add_le_add le_rfl ?_)
  rw [← sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (energy_sum _ _) zero_le_two).trans ?_
  rw [mul_assoc (2*T),mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul hT ?_
    (sum_nonneg fun _ _ => energy_nonneg _) ((Nat.cast_nonneg _).trans hT)) zero_le_two
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [← sub_smul,← Complex.ofReal_sub,energy_smul,mul_comm C]
  exact mul_le_mul (sqrt_diff_sq (hp i hi) (hq i hi)) (hf i hi) (energy_nonneg _) (abs_nonneg _)


end LogRank.MarkedPoly
