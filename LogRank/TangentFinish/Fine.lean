module
public import LogRank.TangentFinish.Typical
public import LogRank.TangentSym.Main

/-! The simultaneous test bounds control the symmetric moment. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker ComplexConjugate
open PowersBlocks PowersBlocks.Second ScaleTransfer.Coord ScaleCuts

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I] {μ : Law X}
    {u : Signal μ I} {m n p A m₀ L Lr : ℕ} {S k q C D Z : ℝ}

namespace Budget
variable (g : Budget I m n p A m₀ S k q C D Z L Lr)
include g

omit [DecidableEq I] in
lemma strong_one : 1 ≤ strength S Z :=
  one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) g.z) g.cost_one

omit [DecidableEq I] in
lemma strong_cost : 2 * (1024 * strength S Z) ≤ exp (toll S Z) := by
  have hs := g.pos
  have hz := zero_lt_one.trans_le g.z
  rw [toll,exp_log (by positivity),strength,channelCost]
  have h : 0 ≤ √S * Z^3 := by positivity
  linarith only [h]

omit [DecidableEq I] in
lemma count_pos : 1 ≤ n := by
  have h : 1 ≤ (5000*S*S^1000)^10 :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) g.one) (one_le_pow₀ g.one))
  exact_mod_cast h.trans g.long

lemma fine {w : I × (Fin m → I) → ℂ}
    (h : Tests (repack m w) (strength S Z) (S^1000)) :
    cnorm (Transport.sym (Transport.repeated (repack m w) n)) ≤
      (1024 * strength S Z)^n := by
  apply Transport.symmetric_bound (by simp) (one_le_pow₀ g.one)
    (zero_lt_one.trans_le g.strong_one) h.2 h.1
  rw [Fintype.card_option,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  apply le_trans _ g.long
  have hs := g.pos
  gcongr
  exact g.count

end Budget
end LogRank.TangentArity.Cut
