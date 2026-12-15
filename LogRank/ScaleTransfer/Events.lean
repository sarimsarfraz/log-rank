module

public import LogRank.ScaleTransfer.FamilyCost

/-! Finite union estimates and accounting for the two successive restrictions. -/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {X I : Type} [Fintype X] [Fintype I] {μ ν : Law X}
  {P Q : X → Prop} {a z : ℝ}

lemma union_prob (μ : Law X) (P : I → X → Prop) :
    μ.prob (fun x => ∃ i, P i x) ≤ ∑ i, μ.prob (P i) := by
  unfold Law.prob
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  have hn (i : I) (_ : i ∈ univ) : 0 ≤ if P i x then μ x else 0 := by
    split <;> [exact μ.nn _; exact le_rfl]
  split
  next h =>
    obtain ⟨i,hi⟩ := h
    exact (ite_eq_left hi : (if P i x then μ x else 0) = μ x).symm.le.trans
      (single_le_sum hn (mem_univ i))
  exact sum_nonneg hn

lemma union_cost [Nonempty I] (h : Change μ ν a)
    {P : I → X → Prop} (hp : ∀ i, μ.prob (P i) ≤ exp (-z)) :
    ν.prob (fun x => ∃ i, P i x) ≤ exp (a + logCard I - z) := by
  refine (h.prob _).trans (le_trans (mul_le_mul_of_nonneg_left
    ((union_prob _ _).trans (sum_le_sum (s := univ) (fun i _ => hp i))) (exp_pos _).le) ?_)
  have hi : (Fintype.card I:ℝ) ≤ exp (logCard I) := (log_le_iff_le_exp (by positivity)).mp card_log
  rw [sum_const,card_univ,nsmul_eq_mul,sub_eq_add_neg,exp_add,exp_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hi (exp_pos _).le) (exp_pos _).le

lemma keep_good (ha : 2 ≤ a) (hp : exp (-(a/2)) < μ.prob P)
    (hq : μ.prob Q ≤ exp (-a)) :
    ∃ ν, Change μ ν a ∧ ∀ x, 0 < ν x → P x ∧ ¬Q x := by
  let U := fun x => P x ∧ ¬ Q x
  have h₁ := (μ.prob_mono (P := P) (Q := fun x => U x ∨ Q x)
    (fun x hx => or_iff_not_imp_right.mpr fun hn => ⟨hx,hn⟩)).trans (prob_union μ U Q)
  have h₂ : 2*exp (-a) ≤ exp (-(a/2)) := by
    have he : 2 ≤ exp (a/2) := by linarith only [ha,add_one_le_exp (a/2)]
    refine (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans_eq ?_
    rw [← exp_add]
    congr 1
    ring
  have hU : exp (-a) ≤ μ.prob U := by linarith only [hp,hq,h₁,h₂]
  have h₃ := (exp_pos _).trans_le hU
  refine ⟨μ.condition U,(change_condition _ h₃).mono ?_,
    fun x hx => ((μ.condition_pos_iff _ h₃ x).mp hx).2⟩
  have hh := log_le_log (exp_pos _) hU
  rw [log_exp] at hh
  linarith only [hh]

def cost (K e : ℝ) (k : ℕ) := (k:ℝ)*(4*K^(e/8))

namespace Regime

variable {K D R e τ F d : ℝ} {S J u q n : ℕ}
variable {k : ℕ} (r : Regime K D R e τ F d S J u q selectionPower)

include r

lemma margin_cost : (S:ℝ)^129 ≤ K^(e/8) := by
  have he : (e/8)/32 ≤ e/8 := by linarith only [r.prob]
  exact ((pow_le_pow_right₀ r.one (by decide : 129 ≤ selectionPower)).trans r.growth).trans
    (rpow_le_rpow_of_exponent_le (by linarith only [r.size]) he)

lemma experiment_big : 100 ≤ K^(e/8) :=
  r.hundred.trans ((r.major (by decide)).trans r.margin_cost)

lemma level_cost : log (Fintype.card (Fin (J+1))) ≤ K^(e/8) := by
  have hh : Fits (S:ℝ) (J+1:ℕ) 2 := by
    rw [Nat.cast_succ]
    exact (Fits.small r.two (Nat.cast_nonneg _ ) r.layers).add (Fits.one r.two)
  exact card_log.trans ((hh.finType.upper (by decide)).trans r.margin_cost)

lemma charge (hk : k ≤ rounds S) :
    cost K e k + K^(e/8) + logCard (Signs (signCount S)) - K^(e/3) ≤ -(K^(e/8)) := by
  let a := K^(e/8)
  have hbig : 100 ≤ a := r.experiment_big
  have hp : 0 ≤ a := by linarith only [hbig]
  have hb : 100*(k:ℝ) ≤ a := by
    have hh : (k:ℝ) ≤ (S:ℝ)^128 := by exact_mod_cast hk
    refine (mul_le_mul r.hundred hh (by positivity) r.positive.le).trans ?_
    rw [← pow_succ']
    exact r.margin_cost
  have hs : logCard (Signs (signCount S)) ≤ a := r.signs_cost.trans
    ((pow_le_pow_right₀ r.one (by decide)).trans r.margin_cost)
  have hh : a^2 ≤ K^(e/3) := by
    unfold a
    rw [← rpow_mul_natCast (by linarith only [r.size] : 0 ≤ K)]
    apply rpow_le_rpow_of_exponent_le (by linarith only [r.size])
    push_cast
    linarith only [r.prob]
  change (k:ℝ)*(4*a)+a+logCard (Signs (signCount S))-K^(e/3) ≤ -a
  linarith only [mul_le_mul_of_nonneg_right hb hp,hs,hh,
    mul_le_mul_of_nonneg_right hbig hp,hp]

lemma charge_next (k : ℕ) : cost K e k + K^(e/8) + K^(e/8) ≤ cost K e (k+1) := by
  unfold cost
  rw [Nat.cast_succ]
  linarith only [r.experiment_big]

end Regime

end LogRank.ScaleTransfer.Coord
