module
public import LogRank.TangentFinish.First
public import LogRank.TangentFinish.Right
public import LogRank.TangentChoice.Pair

/-! Deriving both inverse conclusions from a single right-edge estimate. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker ComplexConjugate
open PowersBlocks PowersBlocks.Second ScaleTransfer.Coord ScaleCuts

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I] {μ : Law X}
    {u : Signal μ I} {m n p A m₀ L Lr : ℕ} {S k q C D Z : ℝ}

lemma deficit_le (u : Signal μ I) (n t : ℕ) (ht : t ≤ n) :
    E u t ≤ t * u.II (u.copies (n-1)) := by
  induction t with
  | zero => simp [E_zero]
  | succ t ih =>
    have hm := E_mono u (show t ≤ n-1 by omega)
    simp only [E_increment] at hm
    rw [Nat.cast_succ]
    linarith only [hm,ih (by omega),E_increment u t]

lemma initial (hn : 1 < n) (hg : 1.30*log (n:ℝ) < u.H - (u.copies n).H/n) :
    1.3*log (n:ℝ) ≤ u.II (u.copies (n-1)) := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hh := deficit_le u n n le_rfl
  rw [E] at hh
  have hp := mul_lt_mul_of_pos_right hg hn'
  rw [sub_mul,div_mul_cancel₀ _ hn'.ne'] at hp
  apply le_of_mul_le_mul_right _ hn'
  linarith only [hp,hh]

variable {B H : ℕ}

set_option maxHeartbeats 900000 in
theorem inverse_of_choice (h : RightBound)
    (hop : Operator C L) (hm : Multi C L) (hreg : Regularization Lr)
    (hc : Choice C L Lr B A H) : Inverse B H A := by
  intro X' I' _ _ _ ν a K R e n' hK hD he he' hn hk hd hd' hu hs hg
  obtain ⟨hn',hl,N,J,hN,hf,ht⟩ := hc I' hK hD he he' hn hk hd hd'
  have hn₁ : (1:ℝ) ≤ n' := by exact_mod_cast hn'.le
  have h₁ : (1:ℝ) ≤ (n':ℝ)^((2+R/e)^B) := one_le_rpow hn₁
    (by have : 0 < R := zero_lt_one.trans_le hD; positivity)
  have hn₂ : 1 ≤ ⌈(n':ℝ)^((2+R/e)^B)⌉₊ := by exact_mod_cast h₁.trans (Nat.le_ceil _)
  have ha := first_copy (hs 1 le_rfl (by omega))
  have hp := hf.scope ha
  obtain ⟨t,ht',j,hj,hj',m',hm',hm'',hf'⟩ :=
    signal_failure a hn' hl (initial hn' hg) hN (fun t ht =>
      hp.information (by exact_mod_cast (show t+1 ≤ _ from ht)))
  obtain ⟨w,hb,p',Z',hp',v,hw⟩ := ht t ht' j hj hj' m' hm' hm''
  by_contra hno
  exact hf' (recurrence_step h v hop hm hreg hu (scalar_rebase ha)
    (scalar_rebase (hs m' hm' (by omega))) (failure hno (by linarith only [hK]) hp' hb)
    (w.scope ha) hw)

theorem inverse_of_right (h : RightBound) :
    ∃ B H A : ℕ, 1 ≤ B ∧ 1 ≤ H ∧ 1 ≤ A ∧ Inverse B H A ∧ SmallInverse B H A := by
  obtain ⟨_,C,L,_,_,hC,_,_,_,hop,_,hm⟩ := ScaleCuts.all_estimates
  obtain ⟨Lr,hreg⟩ := ScaleTransfer.regularization
  obtain ⟨B,H,A,hB,hH,hA,hc⟩ := choices C L Lr hC
  exact pair_of_inverse hB hH hA (inverse_of_choice h hop hm hreg hc)
end LogRank.TangentArity.Cut
