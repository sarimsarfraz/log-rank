module
public import LogRank.TangentArity.Budget
public import LogRank.TangentArity.Usual

/-! Some consequences of the parameter bounds used across the argument. -/

@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open PowersBlocks PowersBlocks.Second

variable {I : Type} [Fintype I] {m n p A m₀ L Lr : ℕ} {S k q C D Z : ℝ}

/-- The common approximation accuracy. -/
def accuracy (S : ℝ) (p : ℕ) := 1/S^(1000*p)

namespace Budget
variable (g : Budget I m n p A m₀ S k q C D Z L Lr)
include g

lemma one : 1 ≤ S := by linarith only [g.base]
lemma pos : 0 < S := zero_lt_one.trans_le g.one
lemma z : 1 ≤ Z := by linarith only [g.levels,g.width]
lemma power {j : ℕ} (hj : j ≤ 2000*p) : S^j ≤ q :=
  (pow_le_pow_right₀ g.one hj).trans g.envelope
lemma size : S ≤ q := by simpa using g.power (by have := g.order; omega : 1 ≤ 2000*p)
lemma cap : S^p ≤ q := g.power (by omega)
lemma small : accuracy S p ≤ 1 :=
  one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ g.one) |>.trans_eq (one_div_one)
lemma positive : 0 < accuracy S p := one_div_pos.mpr (pow_pos g.pos _)
lemma inverse : 1/q ≤ accuracy S p :=
  one_div_le_one_div_of_le (pow_pos g.pos _) (g.power (by omega))
lemma alphabet : (Fintype.card (Outcome (bandWidth D S)):ℝ) ≤ Z := by
  rw [Fintype.card_fin,Nat.cast_succ]
  exact (add_le_add (Nat.floor_le (by linarith only [g.width] :
    0 ≤ bandWidth D S / 8)) le_rfl).trans g.levels
lemma levels_le : (Fintype.card (Outcome (bandWidth D S)):ℝ) ≤ S := by
  rw [Fintype.card_fin,Nat.cast_succ]
  exact (add_le_add ((Nat.floor_le (by linarith only [g.width])).trans g.top) le_rfl).trans g.cost
lemma field (l : Outcome (bandWidth D S)) : exp (score l) ≤ S^p :=
  (le_log_iff_exp_le (pow_pos g.pos _)).mp ((score_bound g.width l).trans g.top)

lemma small_tail {P : ℝ} (hp : 0 < P) (hu : P ≤ q) :
    2 * exp (-k*((accuracy S p ^ 2 / 2) / P^2)^2) ≤ exp (-(q^80000)) := by
  have hq := g.room.pos
  have hk : 0 ≤ k := (pow_nonneg hq.le _).trans g.room.large
  have hn : 1/q^8 ≤ accuracy S p ^ 2 / 2 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) g.inverse 2) (by norm_num))
    have ht : 2 ≤ q^6 := (by linarith only [g.room.size] : 2 ≤ q).trans
      (by simpa using g.room.mono (show 1 ≤ 6 by decide))
    field_simp
    exact ht
  have hh : 1 ≤ exp (q^100) := one_le_exp_iff.mpr (by positivity)
  refine le_trans ?_ ((le_mul_of_one_le_left (by positivity) hh).trans g.room.gridCost)
  rw [neg_mul,neg_mul]
  gcongr 2 * exp (-(k * (?_ / ?_ ^ 2) ^ 2))

end Budget
end LogRank.TangentArity.Cut
