module
public import LogRank.ScaleSigns.Flip

/-! Trace recursion for a finite series of symmetric matrices. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleSigns
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {S I J : Type} [Fintype S] [Fintype I] [Fintype J]
  {A B H : Mat I} {r c D : ℝ} {n p : ℕ}

variable [DecidableEq I] {F : S → Mat I}

omit [DecidableEq I] [Fintype I] in
lemma series_symm (hf : ∀ s, (F s)ᵀ = F s) (b : S → Bool) : (series F b)ᵀ = series F b := by
  simp only [series,Matrix.transpose_sum,transpose_smul,hf]

lemma even_psd (ha : Aᵀ = A) (hn : Even n) : (A^n).PosSemidef := by
  obtain ⟨e,x,rfl⟩ := diag ha
  rw [op_pow]
  exact e.op_psd fun i => hn.pow_nonneg _

lemma expect_exchange (hf : ∀ s, (F s)ᵀ = F s) (hn : Even n) (s : S) :
    (signs S).E (fun b => coin s b * (F s * (series F b)^(n+1)).trace) ≤
      2*(n+1:ℝ) * (signs S).E (fun b => ((F s)^2 * (series F b)^n).trace) := by
  let g b := (F s * (series F b)^(n+1)).trace
  let t b := ((F s)^2 * (series F b)^n).trace
  have hh : (signs S).E (fun b => coin s b * (g b - g (turn s b))) ≤
      (signs S).E (fun b => 2*(n+1:ℝ)*(t b + t (turn s b))) :=
    (signs S).E_mono fun b _ => exchange hn (coin_sq s b) (series_symm hf _)
      (series_symm hf _) (hf s) (series_diff F b s)
  rw [E_diff,Law.E_mul_left,Law.E_add,E_turn s t] at hh
  change (signs S).E (fun b => coin s b * g b) ≤ 2*(n+1:ℝ) * (signs S).E t
  linarith only [hh]

def moment (F : S → Mat I) (m : ℕ) := (signs S).E fun b => ((series F b)^(2*m)).trace

lemma moment_nonneg (hf : ∀ s, (F s)ᵀ = F s) (m : ℕ) : 0 ≤ moment F m :=
  (signs S).E_nonneg fun b => (even_psd (series_symm hf b) (even_two_mul _)).trace_nonneg

lemma trace_step (F : S → Mat I) (m : ℕ) (b : S → Bool) :
    ((series F b)^(2*(m+1))).trace =
      ∑ s, coin s b * (F s * (series F b)^(2*m+1)).trace := by
  rw [show 2*(m+1) = 2*m+1+1 by omega,pow_succ']
  conv_lhs => arg 1; lhs; rw [series]
  simp only [Finset.sum_mul,Matrix.smul_mul,trace_sum,trace_smul,smul_eq_mul]

theorem moment_step (hf : ∀ s, (F s)ᵀ = F s)
    (hd : Dom (∑ s, (F s)^2) (c • (1 : Mat I))) (m : ℕ) :
    moment F (m+1) ≤ 2 * (2*m+1:ℝ) * (c * moment F m) := by
  let t (s : S) (b : S → Bool) := ((F s)^2 * (series F b)^(2*m)).trace
  have ht : (signs S).E (fun b => ∑ s, t s b) ≤ c * moment F m := by
    unfold moment
    rw [← Law.E_mul_left]
    apply Law.E_mono
    intro b _
    simpa only [t,Finset.sum_mul,trace_sum,Matrix.smul_mul,Matrix.one_mul,trace_smul,smul_eq_mul]
      using hd.pair (even_psd (series_symm hf b) (even_two_mul m))
  rw [Law.E_sum _ t] at ht
  unfold moment at *
  simp only [trace_step]
  rw [Law.E_sum _ (fun s b => coin s b * (F s * (series F b)^(2*m+1)).trace)]
  apply le_trans _ (mul_le_mul_of_nonneg_left ht (by positivity))
  rw [Finset.mul_sum]
  exact sum_le_sum fun s _ => by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using expect_exchange hf (even_two_mul m) s

theorem moment_bound (hf : ∀ s, (F s)ᵀ = F s) (hc : 0 ≤ c)
    (hd : Dom (∑ s, (F s)^2) (c • (1 : Mat I))) (m : ℕ) :
    moment F m ≤ (Fintype.card I : ℝ) * (4*m*c)^m := by
  induction m with
  | zero => simp [moment]
  | succ m ih =>
    rw [pow_succ,Nat.cast_succ]
    refine (moment_step hf hd m).trans ?_
    have ht : (2 * (2*m+1:ℝ)) * c ≤ 4*(m+1:ℝ)*c :=
      mul_le_mul_of_nonneg_right (by linarith) hc
    rw [← mul_assoc,mul_comm _ (moment F m)]
    conv_rhs => rw [← mul_assoc]
    exact mul_le_mul (ih.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (by linarith) hc) m)
      (by positivity))) ht (by positivity) (by positivity)

end LogRank.ScaleSigns
