module
public import LogRank.Stretched.Mass

/-! The coefficient loss, with a margin for the two posterior errors. -/
@[expose] public section
noncomputable section
namespace LogRank.Stretched
open Heat Entropy Entropy.Law Finset Real
open scoped Classical

variable {G I : Type} [Fintype G] [AddCommGroup G] [Fintype I] [DecidableEq I]
  {η : Law G} {K L : ℝ} {d D : ℕ}

theorem log_two_small : log 2 ≤ 7/10 := by
  rw [log_le_iff_le_exp (by norm_num)]
  refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 7/10) 4)
  norm_num [sum_range_succ,Nat.factorial]

theorem degree_cost (D : ℕ) : (2:ℝ) ^ (40 * D^2) ≤ exp (28 * (D:ℝ)^2) := by
  rw [← log_le_iff_le_exp (by positivity),log_pow]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right log_two_small (sq_nonneg (D:ℝ))]

theorem inverse_margin {n : ℕ} (h : Scale d D n K L) :
    (2:ℝ) ^ (40 * D^2) * (exp (-30 * (D:ℝ)^2) + 2*exp (-40*(D:ℝ)^2)) <
      (1/4 * exp (-((D:ℝ)^2/4)))^2 := by
  have hh : exp (-40*(D:ℝ)^2) ≤ exp (-30*(D:ℝ)^2) :=
    exp_le_exp.mpr (by linarith only [sq_nonneg (D:ℝ)])
  have hb : exp (-30 * (D:ℝ)^2) + 2*exp (-40*(D:ℝ)^2) ≤ 3 * exp (-30*(D:ℝ)^2) :=
    by linarith only [hh]
  refine lt_of_le_of_lt (mul_le_mul (degree_cost D) hb (by positivity) (exp_pos _).le) ?_
  rw [mul_left_comm,← exp_add,mul_pow,sq (exp _),← exp_add]
  have h' : 48 * exp (28*(D:ℝ)^2 + -30*(D:ℝ)^2) <
      exp (-((D:ℝ)^2/4) + -((D:ℝ)^2/4)) :=
    absorb_exp_lt (by linarith only [h.dD,h.D2,h.d1])
  linarith only [h']

theorem compare_squares (h : Scale d D (Fintype.card I) K L)
    (hs : small η K d) (hb : ShortBound η K d) (σ : G → ℂ) (hu : ∀ a, ‖σ a‖ = 1)
    {u : ℝ} (hup : ∀ χ : AddChar G ℂ,
      (η.samples I).E (fun x => squareMass (sets I D) (poly η K σ χ x)) ≤
        u + 2*exp (-40*(D:ℝ)^2)) : exp (-30*(D:ℝ)^2) ≤ u := by
  let r := uniform (AddChar G ℂ)
  let μ := η.samples I
  let f (χ : AddChar G ℂ) (x : I → G) := ∑ s ∈ sets I D, ‖poly η K σ χ x s‖
  have hh := mass_lower h hs hb σ hu
  have ht := pow_le_pow_left₀ (by positivity) hh 2
  have hD : 1 ≤ D := Nat.one_le_cast.mp h.D1
  have h₁ (χ : AddChar G ℂ) : (μ.E (f χ)) ^ 2 ≤
      (2:ℝ)^(40 * D^2) * (u + 2*exp (-40*(D:ℝ)^2)) := by
    refine (μ.sq_E_le _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hup χ) (by positivity))
    rw [← E_mul_left]
    refine μ.E_mono fun x _ => ?_
    exact squarefree_coefficient_bound D hD I _ (poly η K σ χ x)
      (fun s hs' => (mem_sets _).mp hs')
  have h₂ := (r.sq_E_le (fun χ => μ.E (f χ))).trans
    (r.E_le_of_forall_le (fun χ _ => h₁ χ))
  have h₃ := (inverse_margin h).trans_le (ht.trans h₂)
  exact le_of_add_le_add_right (lt_of_mul_lt_mul_left h₃ (by positivity)).le

end LogRank.Stretched
