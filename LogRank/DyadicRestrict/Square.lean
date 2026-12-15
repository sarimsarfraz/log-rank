module
public import LogRank.DyadicRestrict.Mass
public import LogRank.Cancellation
public import Mathlib.Basic.Real.Sign

/-!
# The exact signed convolution square on the generated frequency group
-/

@[expose] public section
noncomputable section
namespace LogRank.Dyadic
open Entropy Entropy.Law Finset Real
open scoped Classical ComplexConjugate

variable {G : Type} [AddCommGroup G] [Fintype G] {f : G → Bool}

theorem walsh_square (hG : ∀ x : G, x+x = 0) (f : G → Bool) (h : freq f) :
    (∑ a : freq f, walsh f a * walsh f (h-a)) = if h = 0 then 1 else 0 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp only [Complex.ofReal_mul,walsh_eq hG]
  have he : (∑ a : freq f, coeff f a.val * coeff f (h-a).val) = convSq (coeff f) h.val := by
    refine sum_of_injOn (fun a : freq f => a.val) Subtype.val_injective.injOn
      (fun _ _ => mem_univ _) ?_ (fun _ _ => rfl)
    intro a _ ha
    have hn : a ∉ support f := fun hs => ha ⟨⟨a,mem_freq hs⟩,mem_univ _,rfl⟩
    simp [not_ne_iff.mp (mt mem_support.mpr hn)]
  rw [he,sign_convolution]
  have hz : h.val = 0 ↔ h = 0 := ⟨fun h0 => Subtype.ext h0,fun hh => by rw [hh]; rfl⟩
  simp only [hz]
  split <;> simp

/-- A signed square root of the tilted spectral measure. -/
def signed (f : G → Bool) (w : Law (freq f)) (N : ℕ) (a : freq f) : ℝ :=
  walsh f a * exp (price w N a / 2) / √(Z (spectrum f) w N)

variable (w : Law (freq f)) (N : ℕ)

theorem signed_sq (hG : ∀ x : G, x+x = 0) (a : freq f) :
    signed f w N a ^ 2 = tilt (spectrum f) w N a := by
  rw [signed,tilt_apply,div_pow,mul_pow,walsh_sq hG,sq (exp _),← exp_add,add_halves,
    Real.sq_sqrt (Z_pos _ _ _).le]

theorem signed_eq (hG : ∀ x : G, x+x = 0) (a : freq f) :
    signed f w N a = Real.sign (walsh f a) * √(tilt (spectrum f) w N a) := by
  have hu (x : ℝ) : Real.sign x * |x| = x := by
    rcases lt_trichotomy x 0 with h|rfl|h
    · rw [Real.sign_of_neg h,abs_of_neg h]; ring
    · simp
    · rw [Real.sign_of_pos h,abs_of_pos h,one_mul]
  rw [← signed_sq w N hG,Real.sqrt_sq_eq_abs,signed,abs_div,abs_mul,
    abs_of_pos (exp_pos _),abs_of_nonneg (Real.sqrt_nonneg _),
    ← mul_div_assoc,← mul_assoc,hu]

theorem signed_norm (hG : ∀ x : G, x+x = 0) :
    ∑ a, signed f w N a ^ 2 = 1 := by
  simp_rw [signed_sq w N hG]
  exact (tilt (spectrum f) w N).total

lemma signed_pair (a b : freq f) :
    k w N a b * signed f w N a * signed f w N b =
      exp (price w N (a+b) / 2) / Z (spectrum f) w N * (walsh f a * walsh f b) := by
  have he : k w N a b * exp (price w N a / 2) * exp (price w N b / 2) =
      exp (price w N (a+b) / 2) := by
    rw [k,← exp_add,← exp_add]
    congr 1
    ring
  rw [← he,← Real.sq_sqrt (Z_pos (spectrum f) w N).le,signed,signed]
  ring

theorem signed_square (hG : ∀ x : G, x+x = 0) (h : freq f) :
    (∑ a : freq f, k w N a (h-a) * signed f w N a * signed f w N (h-a)) =
      if h = 0 then 1 / Z (spectrum f) w N else 0 := by
  simp_rw [signed_pair,add_sub_cancel]
  rw [← mul_sum,walsh_square hG]
  split
  · next he => simp [he]
  · simp

end LogRank.Dyadic
