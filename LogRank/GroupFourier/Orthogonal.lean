module

public import LogRank.GroupFourier.Analysis
public import LogRank.ProductSpec
public import LogRank.Rank

/-! Weighted Parseval, orthogonality and elementary norm inequalities. -/
@[expose] public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate Matrix Classical
open Finset
namespace LogRank.GroupEntropy.Table

variable {G A : Type} [Group G] [Fintype G] [Fintype A] (P : Table G A)

theorem sum_expand_mul (a : A) (f : G → ℂ) (v : P.Space a) :
    (∑ g, conj (f g) * P.expand a v g) =
      ((Fintype.card G : ℂ) / P.dim a ^ 2) * ⟪P.hat a f, v⟫_ℂ := by
  rw [inner_hat]
  have hd := P.dim_ne a
  have hn : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

theorem expand_inner (a : A) (u v : P.Space a) :
    ∑ g, conj (P.expand a u g) * P.expand a v g =
      ((Fintype.card G : ℂ) / P.dim a ^ 2) * ⟪u, v⟫_ℂ := by
  rw [sum_expand_mul,hat_expand]

theorem component_orth {a b : A} (h : a ≠ b) (f t : G → ℂ) :
    ∑ g, conj (P.component a f g) * P.component b t g = 0 := by
  rw [component_apply,component_apply,sum_expand_mul,hat_expand_ne _ h,inner_zero_left,mul_zero]

theorem expand_energy (a : A) (v : P.Space a) :
    ∑ g, ‖P.expand a v g‖ ^ 2 = (Fintype.card G : ℝ) / P.dim a ^ 2 * ‖v‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_natCast, Complex.ofReal_natCast, Complex.ofReal_pow]
  simp_rw [Complex.ofReal_pow, ← Complex.conj_mul']
  rw [expand_inner, inner_self_eq_norm_sq_to_K]
  rfl

theorem component_energy (a : A) (f : G → ℂ) :
    ∑ g, ‖P.component a f g‖ ^ 2 =
      (Fintype.card G : ℝ) / P.dim a ^ 2 * P.weight f a ^ 2 :=
  P.expand_energy a (P.hat a f)

theorem component_le (f : G → ℂ) (a : A) (g : G) :
    ‖P.component a f g‖ ≤ P.weight f a := by
  rw [component_apply,expand_apply,weight]
  simpa only [norm_feat,one_mul] using norm_inner_le_norm (P.feat a g) (P.hat a f)

theorem le_magnitude (f : G → ℂ) (g : G) : ‖f g‖ ≤ P.magnitude f := by
  rw [← P.sum_component f g, magnitude]
  exact (norm_sum_le _ _).trans (sum_le_sum fun a _ => P.component_le f a g)

/-- Orthogonality with arbitrary labels omitted. -/
theorem energy_components (s : Finset A) (f : G → ℂ) :
    ∑ g, ‖∑ a ∈ s, P.component a f g‖ ^ 2 =
      ∑ a ∈ s, ∑ g, ‖P.component a f g‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_pow, ← Complex.conj_mul', map_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  simp_rw [mul_sum]
  rw [sum_comm, sum_eq_single_of_mem a ha]
  exact fun b _ hb => P.component_orth (Ne.symm hb) f f

theorem energy_all (f : G → ℂ) :
    ∑ g, ‖f g‖ ^ 2 = ∑ a, (Fintype.card G : ℝ) / P.dim a ^ 2 * P.weight f a ^ 2 := by
  simpa only [sum_component,component_energy] using P.energy_components univ f

theorem weight_sum_le (s : Finset A) (f : A → G → ℂ) (a : A) :
    P.weight (∑ i ∈ s, f i) a ≤ ∑ i ∈ s, P.weight (f i) a := by
  simp only [weight,map_sum]
  exact norm_sum_le _ _

theorem magnitude_sum_le {I : Type} (s : Finset I) (f : I → G → ℂ) :
    P.magnitude (∑ i ∈ s, f i) ≤ ∑ i ∈ s, P.magnitude (f i) := by
  simp only [magnitude,weight,map_sum]
  rw [sum_comm (s := s)]
  exact sum_le_sum fun _ _ => norm_sum_le _ _

theorem magnitude_active (f : G → ℂ) :
    P.magnitude f = ∑ a ∈ P.active f, P.weight f a := by
  unfold magnitude active
  exact (sum_filter_of_ne fun a _ h => norm_ne_zero_iff.mp h).symm

def value (f : G → Bool) (g : G) : ℂ := sign (f g)

omit [Group G] [Fintype G] in
@[simp] lemma value_norm (f : G → Bool) (g : G) : ‖value f g‖ = 1 := by simp [value]

lemma weight_sign (f : G → Bool) (a : A) :
    P.weight (value f) a ≤ P.dim a := by
  have he := P.energy_all (value f)
  simp only [value_norm,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at he
  have h := single_le_sum (f := fun b => (Fintype.card G : ℝ) / P.dim b ^ 2 *
    P.weight (value f) b ^ 2) (fun b _ => by positivity) (mem_univ a)
  rw [← he, div_mul_eq_mul_div, div_le_iff₀ (by have := P.dim_pos a; positivity)] at h
  have hw := (mul_le_mul_iff_right₀ (show (0 : ℝ) < Fintype.card G by positivity)).mp h
  exact le_of_sq_le_sq hw (by positivity)

lemma magnitude_one (f : G → Bool) : 1 ≤ P.magnitude (value f) := by
  simpa using P.le_magnitude (value f) 1

theorem magnitude_le (f : G → Bool) :
    P.magnitude (value f) ≤ ∑ a ∈ P.active (value f), (P.dim a : ℝ) := by
  rw [magnitude_active]
  exact sum_le_sum fun a _ => P.weight_sign f a

end LogRank.GroupEntropy.Table
