module
public import LogRank.TangentOptimize.Trial

/-! Numerical margin shared by optimizer regularization and simultaneous test preparation. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


def threshold (n : ℕ) := 10000*(n+1)

structure Margin (N K α σ : ℝ) (n : ℕ) : Prop where
  base : 2 ≤ K
  large : 2 ≤ N
  rate : 0.05 ≤ α
  rate' : α ≤ 0.2
  slack : 0 < σ
  slack' : σ ≤ 1/100
  inv : 1/σ ≤ N
  room : N^threshold n ≤ log K

namespace Margin
variable {N K α σ : ℝ} {n : ℕ} (p : Margin N K α σ n)
include p

lemma kp : 0 < K := by linarith only [p.base]
lemma k1 : 1 ≤ K := by linarith only [p.base]
lemma ap : 0 < α := by linarith only [p.rate]
lemma unit : 1 ≤ K^(α+σ) :=
  one_le_rpow p.k1 (add_pos p.ap p.slack).le

lemma slack_cost : 2 ≤ K^(σ/2) := by
  have hh := ((PowerLimit.self p.large).mul (PowerLimit.self p.large)).end_le
    (by unfold threshold; omega) p.room
  have he : 2/σ ≤ log K := by
    rw [div_eq_mul_one_div]
    exact (mul_le_mul p.large p.inv (by have := p.slack; positivity)
      (by linarith only [p.large])).trans hh
  rw [Real.rpow_def_of_pos p.kp]
  refine le_trans ?_ (Real.add_one_le_exp _)
  linarith only [(div_le_iff₀ p.slack).mp he]

lemma half_cost : K^(α+σ/2) + log 2 ≤ K^(α+σ) := by
  have hh : 1 ≤ K^(α+σ/2) :=
    Real.one_le_rpow p.k1 (by linarith only [p.ap,p.slack])
  rw [show α+σ=α+σ/2+σ/2 by ring,Real.rpow_add p.kp (α+σ/2) (σ/2)]
  linarith only [mul_le_mul_of_nonneg_left p.slack_cost (zero_le_one.trans hh),
    hh,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

lemma cost {x : ℝ} (hx : 0 < x) (hl : log x ≤ N^50) : x ≤ K^σ := by
  rw [← log_le_log_iff hx (Real.rpow_pos_of_pos p.kp _),Real.log_rpow p.kp,mul_comm]
  apply (div_le_iff₀ p.slack).mp
  rw [div_eq_mul_one_div]
  have h := (PowerLimit.self p.large).mono (by have := p.slack; positivity) p.inv
  exact (mul_le_mul_of_nonneg_right hl h.nn).trans
    (((PowerLimit.self p.large).pow 50).mul h |>.end_le (by unfold threshold; omega) p.room)

lemma reg_cost {d count : ℝ}
    (hI : PowerLimit N 30 (log (2+count))) (hd : PowerLimit N 30 (log (2*d))) :
    (2 + log (2+count) + log (2*d) + 1/(α+σ/2-α))^n ≤ log K := by
  have hs := p.slack
  have hi : PowerLimit N 1 (1/σ) := PowerLimit.basic p.large (by positivity) p.inv
  have h₂ := PowerLimit.basic p.large (by norm_num : (0:ℝ) ≤ 2) p.large
  rw [show 1/(α+σ/2-α) = 2*(1/σ) by rw [show α+σ/2-α=σ/2 by ring]; field_simp]
  exact (((h₂.add hI).add hd).add (h₂.mul hi) |>.pow n).end_le
    (by change 33*n ≤ 10000*(n+1); omega) p.room

lemma regular (hr : Regularization n) {I : Type} [Fintype I] {W : I → Type}
    [∀ i, Fintype (W i)] {d : ℝ} (hd : 1 ≤ d)
    (hI : PowerLimit N 30 (log (2+(Fintype.card I : ℝ))))
    (hd' : PowerLimit N 30 (log (2*d)))
    (hw : ∀ i, (Fintype.card (W i) : ℝ) ≤ K^d)
    (f : ∀ i, X → W i → ℝ) (hf : ∀ i, Bdd μ (f i) 1) :
    ∃ ν : Law X, Change μ ν (K^(α+σ/2)) ∧ (∀ i, Scalar ν K α (f i)) ∧
      (∀ i j, Mixed ν K α (f i) (f j)) ∧
      ∀ i, Mixed ν K α (f i) (fun _ (_ : Unit) => 1) :=
  hr p.base hd p.ap (by linarith only [p.slack]) (by linarith only [p.rate',p.slack'])
    (p.reg_cost hI hd') hw μ f (fun i x hx => (hf i x hx).trans (by norm_num))

end Margin

end LogRank.TangentOptimize
