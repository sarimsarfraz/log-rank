module

public import LogRank.MultiplicativeWalk.Reduce

/-!
# A direct logarithmic protocol under logarithmically many omissions
-/

@[expose] public section
noncomputable section
namespace LogRank.MultiplicativeWalk
open Finset Module
open scoped Classical

variable {I X Y : Type}

open Fractional Real

lemma zero_terminal {u : ℝ} (hu : u < 1) : Terminal u 0 := by
  intro X Y _ _ f h
  let M := Matrix.of fun x y => sign (f x y)
  have hz : M.rank < 1 := by exact_mod_cast lt_of_le_of_lt h hu
  obtain ⟨A,_,hc,hs⟩ := basis_exists M univ univ
  rw [rankOn_univ] at hc
  have he : A = ∅ := card_eq_zero.mp (by omega)
  have hf : f = fun _ _ => false := by
    funext x y
    obtain ⟨_,ha⟩ := hs x (mem_univ _)
    have hh := ha y (mem_univ _)
    rw [he,sum_empty] at hh
    exact False.elim (sign_ne (f x y) hh)
  rw [hf]
  exact Protocol.leaf false _

lemma half_power (d : ℕ) :
    (2 * ((1:ℝ)/4))^(Nat.clog 2 (2*d)) * d < 1 := by
  let h := Nat.clog 2 (2*d)
  have hh : 2 * (d:ℝ) ≤ (2:ℝ)^h := by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (2*d)
  have hp : 0 < (2:ℝ)^h := by positivity
  rw [show 2 * ((1:ℝ)/4) = 2⁻¹ by norm_num,inv_pow,inv_mul_lt_iff₀ hp]
  linarith

lemma log_clog {d : ℕ} (hd : 1 ≤ d) :
    log (d:ℝ) ≤ Nat.clog 2 d := by
  have hh : (d:ℝ) ≤ (2:ℝ)^(Nat.clog 2 d) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) d
  have he := log_le_log (by positivity : (0:ℝ) < d) hh
  rw [log_pow] at he
  have h₂ : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  exact he.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) h₂)

theorem adaptive_log_bound : AdaptiveLogBound := by
  intro I X Y _ _ _ χ f W d hd hv hp
  let h := Nat.clog 2 (2*d)
  have hh : 1 ≤ h := Nat.clog_pos (by decide) (by omega)
  have he := adaptive_reduction χ f W d h 0 (1/4) hd hh (by norm_num) le_rfl hv hp
    (zero_terminal (half_power d))
  have hn : ⌈log (2*(d:ℝ)) / (1/4)⌉₊ ≤ 4*h := by
    have hl : log (2*(d:ℝ)) ≤ h := by
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using log_clog (d := 2*d) (by omega)
    rw [Nat.ceil_le]
    push_cast
    linarith
  apply he.mono
  rw [Nat.zero_add,bill]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _
    (show ⌈log (2*(d:ℝ)) / (1/4)⌉₊ + h ≤ 5*h by omega)) _

theorem log_bound : LogBound := by
  intro I X Y _ _ _ χ f W d hd hv hp
  exact adaptive_log_bound χ f W d hd hv (hp.adaptive (Nat.clog_pos (by decide) (by omega)))

#print axioms adaptive_log_bound
#print axioms log_bound

end LogRank.MultiplicativeWalk
