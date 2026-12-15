module
public import LogRank.PowersBlocks.Telescoping
public import LogRank.PowersEntropy.Diminishing

/-! A comparison between one independent input and a common input in
the remaining registers. The expense here is logarithmic in m. -/
@[expose] public section
noncomputable section
namespace LogRank.PowersBlocks
open PowersEntropy Entropy Matrix Finset Real
open scoped Classical Matrix

variable {X ι κ α β : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
  [DecidableEq ι] [DecidableEq κ] {R m n N : ℕ} {K U d : ℝ}

variable {F : ℕ → ℝ}

def DecreasingSteps (F : ℕ → ℝ) : Prop :=
  ∀ i : ℕ, F (i+2) - F (i+1) ≤ F (i+1) - F i

lemma DecreasingSteps.window (h : DecreasingSteps F) (i j : ℕ) (hj : i ≤ j) (t : ℕ) :
    F (j+t) - F j ≤ F (i+t) - F i := by
  have hm : Antitone (fun k => F (k+1) - F k) := antitone_nat_of_succ_le h
  induction t with
  | zero => simp
  | succ t ih =>
    have h₁ : F (j+t+1) - F (j+t) ≤ F (i+t+1) - F (i+t) := hm (Nat.add_le_add_right hj t)
    rw [← Nat.add_assoc,← Nat.add_assoc]
    linarith only [h₁,ih]

lemma DecreasingSteps.blocks (h : DecreasingSteps F) (i j : ℕ) (hj : i ≤ j) (t q : ℕ) :
    F (j+q*t) - F j ≤ q * (F (i+t) - F i) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hw := h.window i (j+q*t) (by omega) t
    rw [Nat.succ_mul,← Nat.add_assoc,Nat.cast_succ]
    linarith only [hw,ih]

theorem DecreasingSteps.split (h : DecreasingSteps F) (hz : F 0 = 0) (m n : ℕ) :
    ((m+1:ℕ):ℝ) * (F n + F (m*n) - F ((m+1)*n)) ≤
    ((2*(m+1):ℕ):ℝ) * F n - F (2*(m+1)*n) := by
  have h₁ := h.blocks 0 0 le_rfl n (m+1)
  have h₂ := h.blocks (m*n) ((m+1)*n) (by rw [Nat.succ_mul]; omega) n (m+1)
  rw [zero_add,zero_add,hz] at h₁
  rw [← Nat.succ_mul,← two_mul,← Nat.mul_assoc] at h₂
  push_cast at *
  linarith only [h₁,h₂]

lemma log_two : 1/2 ≤ log 2 ∧ log 2 ≤ 1 := by
  constructor
  · have hh := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
    rw [log_inv] at hh
    linarith
  · linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem split_interval (e : Ensemble X ι) (h : Scale (m+1) U d)
    (hb : log (Fintype.card ι:ℝ) ≤ d*U) :
    ∃ N : ℕ, 0 < N ∧ (N:ℝ) ≤ exp (U/4) ∧
      e.H N + e.H (m*N) - e.H ((m+1)*N) ≤ N * (16*d*log (2*((m:ℝ)+1))) := by
  have hl : log ((2*(m+1):ℕ):ℝ) ≤ U/8 := by
    rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by positivity)]
    linarith only [h.upper,h.large,log_two.2]
  obtain ⟨N,hN,hs,hf⟩ := interval e h hb (by omega : 2 ≤ 2*(m+1)) hl
  have hd : DecreasingSteps e.H := diminishing e
  have hz : e.H 0 = 0 := le_antisymm (by simpa using H_le e 0) (e.ρ 0).H_nonneg
  refine ⟨N,hN,hs,le_of_mul_le_mul_left ?_ h.mpos⟩
  exact ((hd.split hz m N).trans hf).trans_eq (by push_cast; ring)

end LogRank.PowersBlocks
