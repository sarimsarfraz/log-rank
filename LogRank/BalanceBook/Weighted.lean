module
public import LogRank.MonoidTest.Average

/-!
# Cancellation after changing amplitudes

All functions on G use normalized counting measure. Terms in a
retained list are unit vectors. Changing their real weights costs
at most the sum of the absolute changes.
-/
@[expose] public section
noncomputable section
namespace LogRank.BalanceBook
open Entropy Entropy.Law MonoidTest Finset Real
open scoped Classical ComplexConjugate InnerProductSpace

variable {I G : Type} [Fintype G] [Nonempty G]

theorem zero_size : size (0 : G → ℂ) = 0 := by simp [size,energy]

theorem size_le {f : G → ℂ} {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ g : G → ℂ, ‖ip g f‖ ≤ size g * B) : size f ≤ B := by
  rcases (size_nonneg f).eq_or_lt with hz|hp
  · exact hz.ge.trans hb
  have hh := h f
  rw [ip_self,Complex.norm_real,Real.norm_of_nonneg (energy_nonneg _),← size_sq,sq] at hh
  exact le_of_mul_le_mul_left hh hp

theorem triangle (f g : G → ℂ) : size (f+g) ≤ size f + size g := by
  apply size_le (add_nonneg (size_nonneg _) (size_nonneg _))
  intro u
  rw [show ip u (f+g) = ip u f + ip u g by simp only [ip,Pi.add_apply,mul_add,avg_add],mul_add]
  exact (norm_add_le _ _).trans (add_le_add (norm_ip_le _ _) (norm_ip_le _ _))

theorem scale (f : G → ℂ) {c : ℝ} (hc : 0 ≤ c) : size ((c:ℂ) • f) = c * size f := by
  apply (sq_eq_sq₀ (size_nonneg _) (mul_nonneg hc (size_nonneg _))).mp
  rw [size_sq,mul_pow,size_sq]
  simp only [energy,Pi.smul_apply,smul_eq_mul,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg hc,mul_pow,E_mul_left]

def mix (u : I → G → ℂ) (w : I → ℝ) (s : Finset I) : G → ℂ :=
  ∑ i ∈ s, (w i:ℂ) • u i

theorem size_mix (u : I → G → ℂ) (w : I → ℝ) (s : Finset I)
    (hu : ∀ i ∈ s, w i ≠ 0 → size (u i) = 1) :
    size (mix u w s) ≤ ∑ i ∈ s, |w i| := by
  apply size_le (sum_nonneg fun i _ => abs_nonneg _)
  intro g
  have he : ip g (mix u w s) = ∑ i ∈ s, (w i:ℂ) * ip g (u i) := by
    simp only [ip,mix,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum,← avg_mul_left]
    rw [avg_sum]
    exact sum_congr rfl fun i _ => avg_congr fun x => by ring
  rw [he,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  by_cases h : w i = 0
  · simp [h]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_right (by simpa [hu i hi h] using norm_ip_le g (u i)) (abs_nonneg _)

theorem adjust (u : I → G → ℂ) (p q : I → ℝ) (s : Finset I) {c : ℝ} (hc : 0 ≤ c)
    (hu : ∀ i ∈ s, size (u i) = 1) :
    size (mix u q s) ≤ c * size (mix u p s) + ∑ i ∈ s, |q i - p i * c| := by
  let w (i : I) := q i - p i * c
  have he : mix u q s = (c:ℂ) • mix u p s + mix u w s := by
    rw [mix,mix,mix,Finset.smul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [smul_smul,← add_smul]
    congr 1
    simp only [w,Complex.ofReal_sub,Complex.ofReal_mul]
    ring
  rw [he]
  refine (triangle _ _).trans (add_le_add (scale _ hc).le ?_)
  exact size_mix u w s (fun i hi _ => hu i hi)

theorem adjust_cancel (u : I → G → ℂ) (p q : I → ℝ) (s : Finset I)
    {c δ : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hu : ∀ i ∈ s, size (u i) = 1) (h : size (mix u p s) ≤ δ * ∑ i ∈ s, p i) :
    size (mix u q s) ≤ δ * (∑ i ∈ s, q i) + 2 * ∑ i ∈ s, |q i - p i * c| := by
  refine (adjust u p q s hc hu).trans ?_
  have hh : c * (∑ i ∈ s, p i) ≤ (∑ i ∈ s, q i) + (∑ i ∈ s, |q i - p i*c|) := by
    rw [mul_sum,← sum_add_distrib]
    exact sum_le_sum fun i _ => by linarith [neg_le_abs (q i - p i * c)]
  have hs : 0 ≤ ∑ i ∈ s, |q i - p i*c| := sum_nonneg (fun _ _ => abs_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left h hc,mul_le_mul_of_nonneg_left hh hd,
    mul_le_mul_of_nonneg_right hd' hs]

end LogRank.BalanceBook
