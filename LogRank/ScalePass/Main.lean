module
public import LogRank.ScalePass.Polynomial

/-! Uniform schedule for polynomial moment approximation at all grades. -/
@[expose] public section
noncomputable section
namespace LogRank.ScalePass
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleTransfer ScaleCuts ScaleNumbers

variable {s : Stage} {A U W δ a b x y u v : ℝ} {n m i j k p q : ℕ}

/-- One pair of constants works for all maximum grades, ambient spaces,
scales and target accuracies. The certificate retains every charge for
the next pass and both coefficient compressions. -/
theorem schedule : ∃ α C : ℝ, 0 < α ∧ α ≤ 1 ∧ 1 ≤ C ∧ Schedule replacementCheck α C := by
  obtain ⟨α,E,L,hE⟩ := all_estimates
  obtain ⟨J,hJ⟩ := regularization
  obtain ⟨d,hd,hpoly⟩ := polynomial α E
  have ha := hE.2.1
  unfold gaugeRate base at ha
  have he : 1 ≤ price d (L+J+10) :=
    le_trans (by exact_mod_cast (show 1 ≤ L+J+10 by omega)) (price_le hd)
  refine ⟨α,price d (L+J+10),hE.1,by linarith only [ha],he,?_⟩
  intro n K δ hn hk hδ hδ' hcost
  obtain ⟨hb,hs,hg,hα,hc⟩ := hpoly n
  let A := (2+n:ℝ)^d
  have ha' : 1 ≤ A := (by norm_num : (1:ℝ) ≤ 10000).trans hb
  let s : Stage :=
    ⟨K,A^3,α,E,1/A^100,L,J,hk,one_le_pow₀ ha',
      one_div_pos.mpr (pow_pos (zero_lt_one.trans_le ha') _),
      one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ ha') |>.trans (by norm_num),hE,hJ⟩
  have g : Shape s (4*n) A := ⟨hb,hs,hg,hα,hc,rfl,rfl⟩
  obtain ⟨hu,hW,hi⟩ := input hδ hδ'
  obtain ⟨k,hk',hsteps⟩ := iterations hn
  have ht := allowance hu hd (L+J+10) hsteps
  have hm : n ≤ 4*n := by omega
  exact g.program k hk' hn hm hu le_rfl hδ hW hi (ht.trans hcost) (cost_le s hm)

end LogRank.ScalePass
