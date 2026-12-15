module
public import LogRank.MonoidHeat.Walk

/-!
# Effect of one specified letter on a bounded test

For a bounded function of the sum of n independent draws, the variance
explained by one named coordinate is at most 1/n of the squared bound.
Use the orthogonality of the n single-coordinate projections.
-/

@[expose] public section
noncomputable section
namespace LogRank.MonoidHeat
open Entropy Finset Real
open scoped Classical

variable {M : Type} [Fintype M] [AddCommMonoid M] (μ : Law M)
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Average a function of a designated coordinate and the total. -/
theorem one_sum (i : I) (f k : M → ℝ) :
    (μ.samples I).E (fun x => f (∑ j, x j) * k (x i)) =
      μ.E (fun a => (walk μ (Fintype.card I - 1)).E (fun t => f (a+t)) * k a) := by
  let J := {j // j ≠ i}
  have hJ : Fintype.card J = Fintype.card I - 1 := by
    dsimp [J]
    rw [Fintype.card_subtype_compl (fun j => j = i), Fintype.card_subtype_eq]
  rw [← hJ,← Law.tensor_const,Law.E_tensor_split _ i]
  refine μ.E_congr fun a _ => ?_
  rw [← E_samples_sum (I := J),← Law.E_mul_right]
  refine (μ.samples J).E_congr fun y _ => ?_
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i]
  simp only [Equiv.piSplitAt_symm_apply]
  congr 3
  exact sum_congr rfl fun j _ => by simp only [dite_eq_right j.property]

omit [AddCommMonoid M] in
lemma sum_orthogonal (k : M → ℝ) (hk : μ.E k = 0) (i : I) :
    (μ.samples I).E (fun x => (∑ j, k (x j)) * k (x i)) = μ.E (fun a => (k a)^2) := by
  simp only [sum_mul,Law.E_sum]
  rw [sum_eq_single i]
  · simp_rw [← sq]
    exact Law.E_tensor_coord (fun _ : I => μ) i (fun a => (k a)^2)
  · intro j _ hj
    rw [← Law.tensor_const,Law.E_tensor_update _ i]
    simp only [Function.update_self,Function.update_of_ne hj,Law.E_mul_left,hk,mul_zero,
      Law.E_const]
  simp

theorem one_variance (s : ℕ) (f : M → ℝ) {B : ℝ} (hf : ∀ a, |f a| ≤ B) :
    let g (a : M) := (walk μ s).E (fun t => f (a+t))
    ((s:ℝ)+1) * μ.E (fun a => (g a - μ.E g)^2) ≤ B^2 := by
  intro g
  let k (a : M) := g a - μ.E g
  have hk : μ.E k = 0 := by simp [k,Law.E_sub]
  let I := Fin (s+1)
  let ρ := μ.samples I
  let F (x : I → M) := f (∑ j, x j)
  let S (x : I → M) := ∑ j, k (x j)
  let V := μ.E (fun a => (k a)^2)
  have he : μ.E (fun a => g a * k a) = V := by
    have h (a : M) : g a * k a = (k a)^2 + μ.E g * k a := by unfold k; ring
    simp only [h,Law.E_add,Law.E_mul_left,hk,mul_zero,add_zero,V]
  have hF (i : I) : ρ.E (fun x => F x * k (x i)) = V := by
    refine (one_sum μ i f k).trans ?_
    rw [show Fintype.card I = s+1 from Fintype.card_fin _, Nat.add_sub_cancel]
    exact he
  have hS (i : I) : ρ.E (fun x => S x * k (x i)) = V := sum_orthogonal μ k hk i
  have h₁ : ρ.E (fun x => F x * S x) = ((s:ℝ)+1) * V := by
    simp only [S, mul_sum, Law.E_sum, hF, sum_const, card_univ, I, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
  have h₂ : ρ.E (fun x => S x * S x) = ((s:ℝ)+1) * V := by
    conv_lhs => arg 2; ext x; rhs; unfold S
    simp only [mul_sum, Law.E_sum, hS, sum_const, card_univ, I, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
  have h₃ : ρ.E (fun x => 2 * (F x * S x) - S x * S x) ≤ B^2 := by
    refine ρ.E_le_of_forall_le fun x _ => ?_
    have h4 : (F x)^2 ≤ B^2 := by
      have hu : |F x| ≤ B := hf _
      simpa using pow_le_pow_left₀ (abs_nonneg _) hu 2
    nlinarith only [h4, sq_nonneg (F x - S x)]
  rw [Law.E_sub, Law.E_mul_left, h₁, h₂, two_mul, add_sub_cancel_right] at h₃
  exact h₃


/-- The change of an arbitrary bounded average after inserting a
fresh input, with the absolute value taken before averaging the input. -/
theorem insertion {s : ℕ} {K : ℝ} (hK : 0 < K) (hs : K ≤ (s:ℝ))
    (f : M → ℝ) {B : ℝ} (hf : ∀ a, |f a| ≤ B) :
    μ.E (fun a => |(p μ s).E (fun t => f (a+t)) - (p μ s).E f|) ≤ 2*B / K^(1/2:ℝ) := by
  let θ := lazyStep μ
  let g (a : M) := (walk θ s).E (fun t => f (a+t))
  let k (a : M) := |g a - θ.E g|
  have h₁ : (θ.E k)^2 ≤ θ.E (fun a => (g a - θ.E g)^2) := by
    simpa only [k, sq_abs] using θ.sq_E_le k
  have h₂ : √K * θ.E k ≤ B := by
    have hv := one_variance θ s f hf
    have h₀ := (abs_nonneg _).trans (hf 0)
    have hk := θ.E_nonneg (f := k) (fun x => abs_nonneg _)
    apply (sq_le_sq₀ (mul_nonneg (sqrt_nonneg _) hk) h₀).mp
    rw [mul_pow, sq_sqrt hK.le]
    exact (mul_le_mul (hs.trans (le_add_of_nonneg_right zero_le_one)) h₁
      (sq_nonneg _) (by positivity)).trans hv
  have h₃ : μ.E (fun a => |g a - g 0|) ≤ 2 * θ.E k := by
    apply (μ.E_mono (g := fun a => k a + k 0) (fun a _ => ?_)).trans
    · rw [Law.E_add, Law.E_const, show θ = lazyStep μ from rfl, E_lazyStep]
      linarith
    have ht := abs_sub_le (g a) (θ.E g) (g 0)
    rw [abs_sub_comm (θ.E g)] at ht
    exact ht
  have he : g 0 = (p μ s).E f := by simp [g,θ,p]
  rw [← he, ← Real.sqrt_eq_rpow]
  refine h₃.trans ((le_div_iff₀ (sqrt_pos.mpr hK)).mpr ?_)
  linarith only [h₂]

end LogRank.MonoidHeat
