module
public import LogRank.Interaction.Hidden.Transition

/-!
# Comparing two next states

Only the two marginals are used. They can agree, or we can take their
uniform mixture by a fair coin. The latter permits the second state to
be the starting state itself.
-/

@[expose] public section
noncomputable section
namespace LogRank.Interaction.Hidden
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {Ω G : Type} [Fintype Ω] [Fintype G] [AddCommGroup G]
  (μ : Law Ω) (U V : Ω → G) (ν : Law G)

def loss : ℝ := μ.E fun w => tv ν (ν.shift (V w - U w)) ^ 2

lemma tail :
    μ.prob (fun w => 1/2 < tv ν (ν.shift (V w - U w))) ≤ 4 * loss μ U V ν := by
  rw [prob_E, loss, ← E_mul_left]
  refine μ.E_mono fun w _ => ?_
  split
  · next h => nlinarith
  exact mul_nonneg (by norm_num) (sq_nonneg _)

lemma loss_compare (r : Law G)
    (hu : ∀ w, 0 < μ w → (ν.shift (U w)).AC r)
    (hv : ∀ w, 0 < μ w → (ν.shift (V w)).AC r) :
    loss μ U V ν ≤
    2 * (μ.E (fun w => (ν.shift (U w)).KL r) + μ.E (fun w => (ν.shift (V w)).KL r)) := by
  rw [← E_add, ← E_mul_left]
  refine μ.E_mono fun w hw => ?_
  rw [tv_shift]
  have ht := tv_triangle (ν.shift (U w)) r (ν.shift (V w))
  rw [tv_comm r] at ht
  refine (pow_le_pow_left₀ (tv_nonneg _ _) ht 2).trans ?_
  linarith only [sq_nonneg (tv (ν.shift (U w)) r - tv (ν.shift (V w)) r),
    tv_sq_le_KL (hu w hw), tv_sq_le_KL (hv w hw)]

lemma loss_equal (h : μ.push U = μ.push V) :
    loss μ U V ν ≤ 4 * info μ (channel ν U) := by
  let r := μ.bind (channel ν U)
  have hr : r = μ.bind (channel ν V) := by
    unfold r
    rw [bind_channel, bind_channel, h]
  have hu (w : Ω) (hw : 0 < μ w) : (ν.shift (U w)).AC r := ac_bind μ (channel ν U) hw
  have hv (w : Ω) (hw : 0 < μ w) : (ν.shift (V w)).AC r := by
    rw [hr]
    exact ac_bind μ (channel ν V) hw
  have he : μ.E (fun w => (ν.shift (V w)).KL r) = μ.E (fun w => (ν.shift (U w)).KL r) := by
    rw [← E_push μ V (fun x => (ν.shift x).KL r), ← h, E_push]
  refine (loss_compare μ U V ν r hu hv).trans_eq ?_
  rw [he, ← two_mul, ← mul_assoc]
  norm_num
  rfl

def coin (μ : Law Ω) : Law (Bool × Ω) := (uniform Bool).pair μ

def either (U V : Ω → G) (t : Bool × Ω) : G := if t.1 then U t.2 else V t.2

lemma E_coin (f : Bool × Ω → ℝ) :
    (coin μ).E f = (μ.E (fun w => f (true,w)) + μ.E (fun w => f (false,w))) / 2 := by
  rw [coin, E_pair, uniform_E]
  simp [add_comm]

lemma coin_pos (i : Bool) {w : Ω} (hw : 0 < μ w) : 0 < coin μ (i,w) := by
  rw [coin, pair_apply, uniform_apply]
  exact mul_pos (by positivity) hw

lemma loss_coin : loss μ U V ν ≤ 4 * info (coin μ) (channel ν (either U V)) := by
  let r := (coin μ).bind (channel ν (either U V))
  have hu (w : Ω) (hw : 0 < μ w) : (ν.shift (U w)).AC r :=
    ac_bind (coin μ) (channel ν (either U V)) (coin_pos μ true hw)
  have hv (w : Ω) (hw : 0 < μ w) : (ν.shift (V w)).AC r :=
    ac_bind (coin μ) (channel ν (either U V)) (coin_pos μ false hw)
  refine (loss_compare μ U V ν r hu hv).trans_eq ?_
  rw [info, E_coin]
  change _ = 4 * ((μ.E (fun w => (ν.shift (U w)).KL r) +
    μ.E (fun w => (ν.shift (V w)).KL r)) / 2)
  ring

open Heat

lemma loss_posterior (X : Ω → G) :
    loss μ U V ν = μ.E (fun w => loss (posterior μ X w) U V ν) :=
  (E_posterior μ X _).symm

lemma loss_risk (X : Ω → G)
    (h : ∀ w, 0 < μ w → (posterior μ X w).push U = (posterior μ X w).push V) :
    loss μ U V ν ≤ 4 * risk μ (posterior μ X) U ν := by
  rw [loss_posterior μ U V ν X, risk, ← E_mul_left]
  exact μ.E_mono fun w hw => loss_equal _ _ _ _ (h w hw)

lemma loss_risk_coin (X : Ω → G) :
    loss μ U V ν ≤
      4 * risk μ (fun w => coin (posterior μ X w)) (either U V) ν := by
  rw [loss_posterior μ U V ν X, risk, ← E_mul_left]
  exact μ.E_mono fun _ _ => loss_coin _ _ _ _

end LogRank.Interaction.Hidden
