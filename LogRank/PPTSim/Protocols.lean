module
public import LogRank.PPTSim.Binary

/-! One-way communication in either direction, with a uniform bit cost for both protocols. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Sim
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X Y I J K L : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Fintype K] [Fintype L]


/-- Each input type is arbitrary and finite. Each direction has its own exact encoder and
decoder. The two encoders use a common length bounded in terms of the numbers of qubits. -/
def OneWay : Prop :=
  ∀ γ : ℝ, 0 < γ → γ ≤ 1/2 → ∃ C : ℝ, 0 < C ∧
  ∀ {a b : ℕ} {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J],
    Fintype.card I ≤ 2^a → Fintype.card J ≤ 2^b →
    ∀ (f : X → Y → Bool) (ρ : X → State I) (σ : Y → State J) (T : Mat (I × J)),
    Decides f ρ σ T γ →
    ∃ k : ℕ, (k:ℝ) ≤ C*((a:ℝ)+1)*((b:ℝ)+1) ∧ Sends f k ∧ Sends (fun y x => f x y) k

lemma bitsize_le {a : ℕ} (ha : Fintype.card I ≤ 2^a) :
    bitsize I ≤ ((a:ℝ)+1)*log 2 := by
  have h₂ := log_pos (show (1:ℝ) < 2 by norm_num)
  by_cases hz : Fintype.card I = 0
  · rw [bitsize,hz,Nat.cast_zero,mul_zero,log_zero]
    positivity
  have hu : (Fintype.card I:ℝ) ≤ 2^a := by exact_mod_cast ha
  rw [bitsize,log_mul (by norm_num) (by positivity)]
  have he := log_le_log (show 0 < (Fintype.card I:ℝ) by positivity) hu
  rw [log_pow] at he
  linarith only [he]

variable [DecidableEq I] [DecidableEq J] {ρ : X → State I} {σ : Y → State J}
    {T : Mat (I × J)} {γ : ℝ} {f : X → Y → Bool}

theorem protocols (hp : ProductBound) (h : Decides f ρ σ T γ) (hγ : 0 < γ) :
    ∃ k : ℕ, (k:ℝ) ≤ 32*coefficient γ/log 2*bitsize I*bitsize J ∧
      Sends f k ∧ Sends (fun y x => f x y) k := by
  let B := rate J γ * bitsize I
  have hB : 0 ≤ B := mul_nonneg (rate_nn _ _) (bitsize_nonneg _)
  refine ⟨binaryLength B,(binaryLength_le hB).trans_eq ?_,sends_of_log _ (rows_bound hp h hγ),
    sends_of_log _ ((rows_bound hp h.exchange hγ).trans_eq ?_)⟩
  · unfold B rate charge
    ring
  · unfold B rate charge
    ring

theorem one_way (hp : ProductBound) : OneWay := by
  intro γ hγ _
  have hc := coefficient_positive hγ
  have h₂ := log_pos (show (1:ℝ) < 2 by norm_num)
  refine ⟨32*coefficient γ*log 2,by positivity,?_⟩
  intro a b X Y I J _ _ _ _ _ _ ha hb f ρ σ T h
  obtain ⟨k,hk,px,py⟩ := protocols hp h hγ
  refine ⟨k,hk.trans ?_,px,py⟩
  calc
    _ ≤ 32*coefficient γ/log 2*(((a:ℝ)+1)*log 2)*(((b:ℝ)+1)*log 2) := by
      apply mul_le_mul _ (bitsize_le hb) (bitsize_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_left (bitsize_le ha) (by positivity)
    _ = _ := by field_simp

end LogRank.PPT.Sim
