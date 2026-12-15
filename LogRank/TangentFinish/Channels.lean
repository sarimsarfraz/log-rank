module
public import LogRank.TangentFinish.Weight

/-! Combining the nonzero levels, level zero and the attenuated branch. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker ComplexConjugate
open PowersBlocks PowersBlocks.Second ScaleTransfer.Coord ScaleCuts

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I] {μ : Law X}
    {u : Signal μ I} {m n p A m₀ L Lr : ℕ} {S k q C D Z : ℝ}

variable {G : Measurement Bool I} {z : ℂ} {x y : X}

def channelCost (S Z : ℝ) := 10^4*√S*Z^2

variable {l : Outcome (bandWidth D S)}

namespace Budget
variable (g : Budget I m n p A m₀ S k q C D Z L Lr)
include g

omit [DecidableEq I] in
lemma cost_one : 1 ≤ channelCost S Z := by
  apply one_le_mul_of_one_le_of_one_le
  · exact one_le_mul_of_one_le_of_one_le (by norm_num) (Real.one_le_sqrt.mpr g.one)
  exact one_le_pow₀ g.z

lemma channel (hx : 0 < μ x) (hy : 0 < μ y) (hz : z.re = 1)
    (hg : ∀ i, Op (G.F i) 1)
    (hl : l ≠ 0 → Tests (Coord.lift (component u m l y (G.F false) *ᵥ u.v x))
      (channelCost S Z) (S^1000)) (b : Bool) :
    Tests (wave u m S p G z x y l b) (channelCost S Z) (S^1000) := by
  cases b
  · by_cases hn : l = 0
    · refine Tests.unit ?_ g.cost_one (one_le_pow₀ g.one)
      have h₀ : exp (score l) ≤ 1 := by simp [hn,score]
      refine (wave_size hx hy l false (hg _) h₀).trans ?_
      rw [phase_keep hz,one_mul]
    · exact (hl hn).scale (phase_keep hz _ _)
  · exact Tests.unit (g.wave_true hx hy hz (hg _) l) g.cost_one (one_le_pow₀ g.one)

lemma combine (hx : 0 < μ x) (hy : 0 < μ y) (hz : z.re = 1)
    (hg : ∀ i, Op (G.F i) 1)
    (hl : ∀ l : Outcome (bandWidth D S), l ≠ 0 →
      Tests (Coord.lift (component u m l y (G.F false) *ᵥ u.v x)) (channelCost S Z) (S^1000)) :
    Tests (repack m (inserted u m D S p G z x y)) (2*Z*channelCost S Z) (S^1000) := by
  rw [expansion]
  have he := Tests.sum (fun l => Tests.sum (g.channel hx hy hz hg (hl l)))
  apply he.mono _ (pow_nonneg g.pos.le _)
  rw [Fintype.card_bool,Nat.cast_ofNat,← mul_assoc,mul_comm _ (2:ℝ)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left g.alphabet (by norm_num))
    (zero_le_one.trans g.cost_one)

end Budget
end LogRank.TangentArity.Cut
