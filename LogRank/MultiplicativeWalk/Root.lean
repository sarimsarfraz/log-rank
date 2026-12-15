module

public import LogRank.MultiplicativeWalk.Cost
public import LogRank.PowersSpec

/-!
# Quantitative exponents from the general cube-root theorem
-/

@[expose] public section
noncomputable section
namespace LogRank.MultiplicativeWalk
open Finset Module
open scoped Classical

variable {I X Y : Type}

open Real

lemma power_split {d : ℕ} (hd : 1 ≤ d) (h : ℕ) :
    let q := (d:ℝ)^(1/(3+h:ℝ))
    1 ≤ q ∧ (2 * (1/(4*q)))^h * d ≤ q^3 ∧ (2 * (1/(4*q)))^h * d ≤ d := by
  intro q
  have h₁ : 1 ≤ q := one_le_rpow (by exact_mod_cast hd) (by positivity)
  have hq : 0 < q := by linarith
  have he : q^(h+3) = d := by
    unfold q
    rw [one_div,show (3+h:ℝ) = ↑(h+3:ℕ) by push_cast; ring]
    exact rpow_inv_natCast_pow (by positivity) (by omega)
  have h₂ : 2 * (1/(4*q)) ≤ 1 := by
    have := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 4) (show 4 ≤ 4*q by linarith)
    linarith
  refine ⟨h₁,?_,mul_le_of_le_one_left (Nat.cast_nonneg _) (pow_le_one₀ (by positivity) h₂)⟩
  calc
    _ = (2 * (1/(4*q)))^h * q^(h+3) := congrArg (_ * ·) he.symm
    _ = (1/2:ℝ)^h * q^3 := by
      rw [pow_add,← mul_assoc,← mul_pow,show 2 * (1/(4*q)) * q = 1/2 by field_simp; ring]
    _ ≤ _ := mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))

theorem adaptive_root_of_cube (hc : Powers.CubeRoot) : AdaptiveRootBound := by
  obtain ⟨C,hC,hcube⟩ := hc
  refine ⟨2*C+4096,by linarith,?_⟩
  intro I X Y _ _ _ χ f W d h hd hh hv hp
  let q := (d:ℝ)^(1/(3+h:ℝ))
  let δ := 1/(4*q)
  let B := ⌊C*q*log (2*(d:ℝ))^7⌋₊
  obtain ⟨h₁,h₂,h₃⟩ := power_split hd h
  change 1 ≤ q at h₁
  have ht : Terminal ((2*δ)^h*d) B := by
    intro A J _ _ g hg
    let r := (Matrix.of fun x y => sign (g x y)).rank
    change (r:ℝ) ≤ _ at hg
    rcases Nat.eq_zero_or_pos r with hr|hr
    · exact (zero_terminal (u := 0) (by norm_num) g
        (show (r:ℝ) ≤ 0 by rw [hr,Nat.cast_zero])).mono (Nat.zero_le _)
    have hrest : (r:ℝ) ≤ q^3 := hg.trans h₂
    have hroot : (r:ℝ)^(1/3:ℝ) ≤ q := by
      refine (rpow_le_rpow (Nat.cast_nonneg _) hrest (by norm_num : (0:ℝ) ≤ 1/3)).trans_eq ?_
      rw [one_div,show (3:ℝ) = ↑(3:ℕ) by norm_num]
      exact pow_rpow_inv_natCast (by positivity) (by decide)
    have hl : log (2*(r:ℝ)) ≤ log (2*(d:ℝ)) :=
      log_le_log (by positivity) (mul_le_mul_of_nonneg_left (hg.trans h₃) (by norm_num))
    have hl' : 0 ≤ log (2*(r:ℝ)) := by linarith only [log_rank hr]
    obtain ⟨n,hn,he⟩ := hcube sign sign_inj (fun b => by cases b <;> simp [sign]) g hr
    refine hn.mono (Nat.le_floor (he.trans ?_))
    exact mul_le_mul (mul_le_mul_of_nonneg_left hroot (by linarith))
      (pow_le_pow_left₀ hl' hl 7) (by positivity) (by positivity)
  have hδ : δ ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  exact ⟨_,adaptive_reduction χ f W d h B δ hd hh (by unfold δ; positivity) hδ hv hp ht,
    add_cost hd _ h h₁ hC⟩

theorem root_of_cube (hc : Powers.CubeRoot) : RootBound := by
  obtain ⟨C,hC,hroot⟩ := adaptive_root_of_cube hc
  refine ⟨C,hC,?_⟩
  intro I X Y _ _ _ χ f W d h hd hh hv hp
  exact hroot χ f W d h hd hh hv (hp.adaptive hh)

#print axioms adaptive_root_of_cube
#print axioms root_of_cube

end LogRank.MultiplicativeWalk
