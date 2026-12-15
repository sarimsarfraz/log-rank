module
public import LogRank.PPTSim.Compare

/-! Information cost of distinguishing the labels with calibrated tests. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Sim
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X Y I J K L : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Fintype K] [Fintype L]


def coefficient (γ : ℝ) := 256/γ^4

def bitsize (I : Type) [Fintype I] := log (2*(Fintype.card I : ℝ))

def charge (J : Type) [Fintype J] (γ : ℝ) := coefficient γ * bitsize J

lemma coefficient_positive {γ : ℝ} (hγ : 0 < γ) : 0 < coefficient γ := by
  unfold coefficient
  positivity

lemma dimension_pos (ρ : State I) : 0 < (Fintype.card I : ℝ) := by
  classical
  obtain ⟨i,_⟩ := ρ.spectrum.exists_pos
  exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)

lemma bitsize_nonneg (I : Type) [Fintype I] : 0 ≤ bitsize I := by
  unfold bitsize
  by_cases h : Fintype.card I = 0
  · simp [h]
  · have hu : (1:ℝ) ≤ Fintype.card I := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr h)
    exact log_nonneg (by linarith only [hu])

lemma charge_nn (J : Type) [Fintype J] (γ : ℝ) : 0 ≤ charge J γ :=
  mul_nonneg (by unfold coefficient; positivity) (bitsize_nonneg _)

lemma state_size [DecidableEq I] (ρ : State I) : ρ.H ≤ bitsize I :=
  ρ.H_le.trans (log_le_log (dimension_pos ρ) (by linarith only [dimension_pos ρ]))

variable [DecidableEq I] [DecidableEq J] {ρ : X → State I} {σ : X → State J}
    {T : Mat (I × J)} {γ : ℝ}

lemma first_cost (μ : Law X) (ρ : X → State I) :
    holevo μ (fun x => repeatState (ρ x)) ≤ 2*holevo μ ρ := by
  rw [two_mul]
  exact holevo_tensor μ ρ ρ

lemma second_cost (μ : Law X) (ρ : X → State I) (σ : X → State J) (ht : Measurement T) :
    holevo μ (fun x => calibrate ht (ρ x) (σ x)) ≤ 2*bitsize J := by
  obtain ⟨x,_⟩ := μ.exists_pos
  have hp := dimension_pos (σ x)
  have he := holevo_le μ (fun x => calibrate ht (ρ x) (σ x))
  simp only [Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat] at he
  rw [bitsize,mul_comm (2:ℝ) (Fintype.card J:ℝ),two_mul,
    ← log_mul (by positivity) (by positivity)]
  exact he

lemma cost_bound (μ : Law X) (ρ : X → State I) (σ : X → State J) (ht : Measurement T)
    (hγ : 0 < γ) :
    holevo μ (fun x => repeatState (ρ x)) *
      holevo μ (fun x => calibrate ht (ρ x) (σ x)) / (γ^2/8)^2 ≤ charge J γ * holevo μ ρ := by
  refine (div_le_div_of_nonneg_right (mul_le_mul (first_cost μ ρ) (second_cost μ ρ σ ht)
    (holevo_nn _ _) (mul_nonneg (by norm_num) (holevo_nn _ _))) (sq_nonneg _)).trans_eq ?_
  unfold charge coefficient
  field_simp
  ring

lemma couple (hp : ProductBound) (μ : Law X) (ht : Measurement T)
    (hγ : 0 < γ) (hs : Separated (discrepancy ρ σ T) γ) :
    ∃ p : Law (X × X), Coupling μ p ∧ p.E mismatch ≤ 1/16 ∧
      info μ p ≤ charge J γ * holevo μ ρ := by
  obtain ⟨p,hc,hi,he⟩ := hp μ (fun x => repeatState (ρ x))
    (fun x => calibrate ht (ρ x) (σ x)) (γ^2/8) (by positivity)
  exact ⟨p,hc,mismatch_le hc hγ hs (small_difference ht he),hi.trans (cost_bound μ ρ σ ht hγ)⟩

end LogRank.PPT.Sim
