module
public import LogRank.ScaleBridge.Parameters
public import LogRank.ScaleBridge.Heavy

/-! The scale and arbitrary-law conclusions from the two moment inputs. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleBridge
open ScaleBalance ScaleNuclear ScaleTransfer ScaleAlgebra Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open Fractional PowersPeel

variable {α C c u t K : ℝ}

lemma protocol_cost (r : ℕ) (ht : t = log (2 + (r:ℝ))) (hK : 17 ≤ K)
    (hk : 2+t ≤ K) :
    100 * (1 + (ScaleBalance.charge K (2+(r:ℝ)) + 4) + log (2*((r+1:ℕ):ℝ))) *
      (1 + log (2*((r+1:ℕ):ℝ))) ≤ K^5 := by
  have hk₀ : 0 ≤ K := by linarith
  have h₁ : 1 + log (2*((r+1:ℕ):ℝ)) ≤ K := by
    rw [log_mul (by norm_num) (by positivity)]
    have hh : log ((r+1:ℕ):ℝ) ≤ t := by
      rw [ht]
      apply log_le_log (by positivity)
      push_cast
      linarith
    linarith only [hk,hh,log_two_le]
  have h₂ : 0 ≤ 1 + log (2*((r+1:ℕ):ℝ)) := by
    have h := log_nonneg (show (1:ℝ) ≤ 2*((r+1:ℕ):ℝ) by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) r])
    linarith
  have h₃ : 1 + (ScaleBalance.charge K (2+(r:ℝ)) + 4) + log (2*((r+1:ℕ):ℝ))
      ≤ 2*K^2 := by
    rw [ScaleBalance.charge,← ht]
    nlinarith only [h₁,hK,mul_le_mul_of_nonneg_left hk hk₀,sq_nonneg K]
  have h₄ : 200 ≤ K^2 := by nlinarith only [hK]
  calc
    _ ≤ 100*(2*K^2)*K := mul_le_mul (mul_le_mul_of_nonneg_left h₃ (by norm_num))
      h₁ h₂ (by positivity)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right h₄ (pow_nonneg hk₀ 3)]

def constant (α C : ℝ) := 5 + exp (coefficient C * onset α (coefficient C))

lemma small_cost (r : ℕ) (ht : t = log (2 + (r:ℝ))) (ht' : 0 ≤ t)
    (hc : 0 < coefficient C) (hu : u ≤ onset α (coefficient C)) :
    ((r+1:ℕ):ℝ) ≤ exp (constant α C * t * exp (-(coefficient C*u))) := by
  have he : exp (coefficient C*u) ≤ constant α C :=
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu hc.le)).trans
      (le_add_of_nonneg_left (by norm_num))
  calc
    _ ≤ exp t := by rw [ht,exp_log (by positivity)]; push_cast; linarith
    _ ≤ _ := by
      rw [exp_le_exp,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),mul_comm t]
      exact mul_le_mul_of_nonneg_right he ht'

lemma large_cost (α C u t : ℝ) (ht : 0 ≤ t) :
    budget C t u ^ 5 ≤ exp (constant α C * t * exp (-(coefficient C*u))) := by
  have he : 5 ≤ constant α C := le_add_of_nonneg_right (exp_pos _).le
  rw [budget,← exp_nat_mul,exp_le_exp,← mul_assoc]
  push_cast
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he ht) (exp_pos _).le

/-- Explicit dependence on the exponent and cost of the joint moment model. -/
theorem protocol_of_model (hA : SquareBound) (hM : ScaleModel.Model α C)
    (hα : 0 < α) (hC : 1 ≤ C) {X Y : Type} [Fintype X] [Fintype Y]
    (g : Bool → ℝ) (hg : Function.Injective g) (f : X → Y → Bool) :
    let r := (Matrix.of fun x y => g (f x y)).rank
    ∃ n : ℕ, Protocol f n ∧ (n:ℝ) ≤ scaleRate (constant α C) (coefficient C) r := by
  intro r
  let t := log (2 + (r:ℝ))
  let u := √(log (2+t))
  have ht : 0 ≤ t := log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have he : exp (u^2) = 2+t := by
    unfold u
    rw [sq_sqrt (log_nonneg (by linarith)),exp_log (by linarith)]
  unfold scaleRate
  rw [neg_mul]
  rcases le_total u (onset α (coefficient C)) with hu|hu
  · obtain ⟨F,hF,hf⟩ := direct g hg f univ univ
    have hh : F = f := funext fun x => funext fun y => hf x (mem_univ _) y (mem_univ _)
    rw [rk,rankOn_univ,hh] at hF
    exact ⟨r+1,hF,small_cost r rfl ht (coefficient_range hC).1 hu⟩
  · obtain ⟨hK,hk,hb⟩ := large_boxes hA hM hα hC r rfl hu he
    have hp : 0 ≤ ScaleBalance.charge (budget C t u) (2+(r:ℝ)) + 4 := by
      have hx : 0 ≤ budget C t u := by linarith
      unfold ScaleBalance.charge
      change 0 ≤ budget C t u * t + budget C t u / 2 + 1 + 4
      positivity
    obtain ⟨d,hd,hc⟩ := protocol hb hg (by omega) hp f (Nat.le_succ _)
    exact ⟨d,hd,hc.trans ((protocol_cost r rfl hK hk).trans (large_cost α C u t ht))⟩

/-- The implication is uniform over the input sets, the encoding and the joint law. -/
theorem of_model (hA : SquareBound) (hM : ScaleModel.Model α C)
    (hα : 0 < α) (hC : 1 ≤ C) : ScaleBound := by
  refine ⟨constant α C,coefficient C,by unfold constant; positivity,(coefficient_range hC).1,?_⟩
  intro X Y _ _ g hg f r
  obtain ⟨n,hn,hb⟩ := protocol_of_model hA hM hα hC g hg f
  exact ⟨⟨n,hn,hb⟩,hn.joint hb⟩

end LogRank.ScaleBridge
