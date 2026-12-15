module
public import LogRank.ScaleCuts.Order

/-! Relative comparison for all slots with a single trace-budgeted error matrix. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleCuts
open ScaleTransfer Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleAlgebra
open ScaleModel (Op)

variable {X I : Type} [Fintype X] [Fintype I] {U : I → Type} [∀ i, Fintype (U i)]
  {μ : Law X} {u : X → ∀ i, U i → ℝ} {A : Mat (∀ i, U i)}
  {C D K a M ε δ : ℝ} {L : ℕ}

lemma multi_budget {L' q : ℕ} (hC : 0 ≤ C) (hD : 1 ≤ D) (ha : 0 < a) (ha' : a ≤ 1)
    (hε : 0 < ε) (hε' : ε ≤ 1) (hl : 2 * (liftDegree C * L) ≤ L')
    (hL : (2+D+q+1/a+log (2/ε))^L' ≤ log K) :
    (2+D+1/a+log (2*4/(ε/loss q (multiplier C D a))))^L ≤ log K := by
  let B := 2+D+q+1/a+log (2/ε)
  have h₁ : 1 ≤ 1/a := (one_le_div ha).mpr ha'
  have h₂ : 0 ≤ log (2/ε) := log_nonneg ((le_div_iff₀ hε).mpr (by linarith))
  have hq := Nat.cast_nonneg (α := ℝ) q
  have hb : 4 ≤ B := by unfold B; linarith
  have hh : (4*B)^(liftDegree C * L) ≤ log K := by
    apply le_trans _ hL
    calc
      _ ≤ (B^2)^(liftDegree C * L) :=
        pow_le_pow_left₀ (by linarith) (by nlinarith) _
      _ ≤ B^L' := by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) hl
  apply raise_precision hC hD ha (by linarith : 4 ≤ 4*B) (by unfold B; linarith)
    (by unfold B; linarith) (by unfold B; linarith) (le_refl 4) hε hε' _ le_rfl hh
  rw [show (2:ℝ)*4/ε = 4*(2/ε) by ring,log_mul (by norm_num) (by positivity)]
  unfold B
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]

theorem multi_of_relative (h : Relative C L) (hC : 0 ≤ C)
    {C' : ℝ} {L' : ℕ} (hc : C ≤ C') (hl : 2 * (liftDegree C * L) ≤ L') :
    Multi C' L' := by
  intro X I _ _ U _ K D a ε hk hd ha ha' hε hε' hL hU μ u hu hs
  let q := Fintype.card I
  let M := multiplier C D a
  let δ := ε/loss q M
  have hm : 1 ≤ M := multiplier_ge hC hd ha
  have hf := loss_ge q hm
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hδ' : δ ≤ 1 := (div_le_one (by linarith : 0 < loss q M)).mpr (hε'.trans hf)
  have hL' := multi_budget hC hd ha ha' hε hε' hl hL
  have hp := independent_psd μ u
  refine order_of_trace (second_psd _ _) hp (by unfold multiplier; positivity) ?_
  intro A hA
  cases isEmpty_or_nonempty (∀ i, U i) with
  | inl h₀ =>
    simp only [trace,sum_of_isEmpty,mul_zero,zero_add]
    positivity
  | inr hz =>
    obtain ⟨z⟩ := hz
    have hh := iterate h hC hk hd hδ hδ' ha ha' hL' hU z hA univ hu
      (fun i _ => hs i) (by simp)
    rw [card_univ,energy,mul_add] at hh
    apply hh.trans
    apply add_le_add
    · refine mul_le_mul_of_nonneg_right ?_ (psd_pair (gram_psd A) hp)
      rw [← pow_mul]
      apply le_trans _ (le_mul_of_one_le_left (by unfold multiplier; positivity)
        (by norm_num : (1:ℝ) ≤ 2))
      exact pow_le_pow_left₀ (by unfold multiplier; positivity) (multiplier_mono hc hd ha) _
    exact (loss_sq q hm ε).trans (le_mul_of_one_le_left (sq_nonneg _) (by norm_num))

end LogRank.ScaleCuts
