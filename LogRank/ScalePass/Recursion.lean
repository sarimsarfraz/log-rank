module
public import LogRank.ScalePass.Ready

/-! Iteration with a fixed amount of logarithmic growth per halving. -/
@[expose] public section
noncomputable section
namespace LogRank.ScalePass
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleTransfer ScaleCuts ScaleNumbers

variable {s : Stage} {A U W δ a b x y u v : ℝ} {n m i j k p q : ℕ}

def steps (i : ℕ) := 300*(i+1)

lemma half_step (hi : n ≤ 2^(i+1)+2) : halfSize n ≤ 2^i+2 := by
  unfold halfSize
  rw [pow_succ] at hi
  omega

lemma clock_step (h : Ladder A U) (i : ℕ) :
    level A (level A U 250) (steps i) ≤ level A U (steps (i+1)) := by
  change A^(steps i)*level A U 250 ≤ _
  rw [← level_add]
  exact h.mono (by unfold steps; omega)

theorem Shape.program (h : Shape s m A) (i : ℕ) {c : ℝ}
    (hi : n ≤ 2^i+2) (hn : 9 ≤ n) (hm : n ≤ m) (hu : 1 ≤ U) (hw : 2 ≤ W)
    (hd : 0 < δ) (hW : Major W U) (hδ : Major δ⁻¹ U)
    (ht : (level A U (steps i))^(degree s) ≤ log s.K) (hc' : cost s m n n ≤ c) :
    Program replacementCheck s.K s.T n m W δ c := by
  induction i generalizing n U W δ c with
  | zero => norm_num at hi; omega
  | succ i ih =>
    have hl : Ladder A U := ⟨h.big,hu⟩
    have hc : (level A U 300)^(degree s) ≤ log s.K :=
      (pow_le_pow_left₀ (hl.pos 300).le (hl.mono (by unfold steps; omega)) _).trans ht
    have g : Plan s m A n U W δ := ⟨h,hn,hm,hu,hw,hd,hW,hδ,hc⟩
    by_cases hn' : n ≤ 20
    · have hs := g.small hn'
      exact .small (s := s) (a := 1/8) (b := 1/8+gap m) rfl rfl
        { hs with cost := hs.cost.trans hc' }
    have hn'' : 21 ≤ n := by omega
    refine .step rfl rfl (g.ready hn'') hc' ?_
    have hl' : Ladder A (level A U 250) := ⟨h.big,hl.ge 250⟩
    have he : Major (exp (-level A U 250))⁻¹ (level A U 250) := by
      rw [← exp_neg,neg_neg]
      exact Major.exp_self _
    exact ih (half_step hi) (half_ge hn'') ((half_le hn).trans hm)
      (hl.ge 250) (g.pass hn'').hw' (g.pass hn'').hδ' (Major.exp_self _) he
      ((pow_le_pow_left₀ (hl'.pos _).le (clock_step hl i) _).trans ht) le_rfl

end LogRank.ScalePass
