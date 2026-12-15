module
public import LogRank.TangentQuantum.Conditional

/-! An exponential moment of the negative part of the spectral score. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


variable [DecidableEq S] [DecidableEq V] {t : Signal μ V} {s : Signal μ S}
  {u : Signal μ U} {J : Matrix (U × S) V ℝ} (h : Lift t s u J)

def Lift.joint (h : Lift t s u J) : Law (V × S) where
  mass z := coupling t s u z.1 z.2
  nn _ := coupling_nn _ _ _ _ _
  total := by rw [Fintype.sum_prod_type]; exact h.total

def score (t : Signal μ V) (s : Signal μ S) (U : Type) [Fintype U] (z : V × S) :=
  log (Fintype.card U : ℝ) + log (mass t z.1) - log (mass s z.2)

lemma Lift.active (h : Lift t s u J) (z : V × S) (hz : 0 < h.joint z) :
    0 < mass t z.1 ∧ 0 < mass s z.2 := by
  change 0 < coupling t s u z.1 z.2 at hz
  constructor
  · exact (mass_nn _ _).lt_of_ne fun he => hz.ne' (coupling_zero _ _ _ z.1 he.symm _)
  · rw [← h.columns]
    exact hz.trans_le (single_le_sum (f := fun i => coupling t s u i z.2)
      (fun i _ => coupling_nn _ _ _ i _) (mem_univ _))

lemma Lift.large [DecidableEq U] (h : Lift t s u J) :
    h.joint.E (score t s U) ≤ log (Fintype.card U : ℝ) - ((u.prod s).H - s.H) := by
  rw [Law.E,Fintype.sum_prod_type]
  exact h.entropy_defect

lemma Lift.small (h : Lift t s u J) {b : ℝ} (hb : Op J b)
    (hu : 0 < Fintype.card U) :
    h.joint.E (fun z => exp (-score t s U z)) ≤ b^2 := by
  let d : ℝ := Fintype.card U
  have hp : 0 < d := Nat.cast_pos.mpr hu
  have he (i : V) (j : S) :
      coupling t s u i j * exp (-score t s U (i,j)) =
        coupling t s u i j / mass t i * (mass s j / d) := by
    rcases (coupling_nn t s u i j).eq_or_lt with hz|hz
    · simp [← hz]
    obtain ⟨h₁,h₂⟩ := h.active (i,j) hz
    change 0 < mass t i at h₁
    change 0 < mass s j at h₂
    change _ * exp (-(log d + log (mass t i) - log (mass s j))) = _
    rw [neg_sub,exp_sub,exp_add,exp_log h₁,exp_log h₂,exp_log hp]
    ring
  change ∑ z : V × S, coupling t s u z.1 z.2 * exp (-score t s U z) ≤ _
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [he,← Finset.sum_mul]
  refine (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (h.charge hb j)
    (div_nonneg (mass_nn s j) hp.le)).trans_eq ?_
  rw [← Finset.mul_sum,← Finset.sum_div,mass_sum]
  change d * b^2 * (1/d) = _
  field_simp

lemma score_negative {z b : ℝ} (hb : 1 ≤ b) :
    max (-z) 0 ≤ 4 * log b + exp (-z) / b^4 := by
  have hb0 : 0 < b := by linarith
  have hp : 0 ≤ 4*log b := mul_nonneg (by norm_num) (log_nonneg hb)
  apply max_le _ (add_nonneg hp (by positivity))
  have hh := Real.log_le_sub_one_of_pos (show 0 < exp (-z) / b^4 by positivity)
  rw [Real.log_div (by positivity) (by positivity),Real.log_exp,Real.log_pow] at hh
  push_cast at hh
  linarith

lemma score_tail {K b : ℝ} {p : Law X} {z : X → ℝ} (hk : 1000 ≤ log K)
    (hb : 1 ≤ b) (hbk : b^1000 ≤ K) (hz : p.E (fun x => exp (-z x)) ≤ (b^2)^2) :
    p.E (fun x => max (-z x) 0) ≤ 0.01 * log K := by
  have hb0 : 0 < b := by linarith
  have hp := Real.log_le_log (by positivity) hbk
  rw [Real.log_pow] at hp
  push_cast at hp
  refine (p.E_mono fun x _ => score_negative (z := z x) hb).trans ?_
  rw [Law.E_add, Law.E_const]
  simp only [div_eq_mul_inv, Law.E_mul_right]
  have hh := mul_le_mul_of_nonneg_right hz (show 0 ≤ (b^4)⁻¹ by positivity)
  rw [show (b^2)^2 * (b^4)⁻¹ = 1 from by field_simp] at hh
  linarith

lemma central {L : ℝ} {p : Law X} {z : X → ℝ} (hl : 0 < L)
    (hu : p.E z ≤ 1.34 * L)
    (hn : p.E (fun x => max (-z x) 0) ≤ 0.01 * L) :
    0.06 ≤ p.prob (fun x => -L ≤ z x ∧ z x ≤ 1.46 * L) := by
  let A x := -L ≤ z x ∧ z x ≤ 1.46 * L
  have hh (x : X) (_hx : 0 < p x) :
      1.46 * L ≤ z x + 2.46 * max (-z x) 0 + 1.46 * L * (if A x then 1 else 0) := by
    split
    · linarith [le_max_left (-z x) 0,le_max_right (-z x) 0]
    next h =>
      simp only [A,not_and] at h
      by_cases hf : -L ≤ z x
      · linarith [le_max_right (-z x) 0,lt_of_not_ge (h hf)]
      · linarith [le_max_left (-z x) 0]
  have hb := p.E_mono hh
  have he : p.E (fun x => if A x then 1 else 0) = p.prob A := by
    rw [Law.prob_E]
    exact p.E_congr fun _ _ => by split_ifs <;> rfl
  rw [Law.E_const,Law.E_add,Law.E_add,Law.E_mul_left,Law.E_mul_left,he] at hb
  change 0.06 ≤ p.prob A
  apply le_of_mul_le_mul_left _ hl
  linarith only [hb,hu,hn,hl]

end LogRank.TangentQuantum
