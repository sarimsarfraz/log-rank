module

public import LogRank.ScaleBundle.Pad

/-!
# The direct sum of independently chosen observations
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

namespace Bundle

variable {H : Type} [Fintype H] {s : ℕ} {Y : Gauge H} {R : ℝ}

abbrev Range (Y : Gauge H) (b : Fin s → Option Y.J) := Σ l, output Y (b l)

def direct (Y : Gauge H) (b : Fin s → Option Y.J) :
    Matrix (Range Y b) (Space s H) ℝ :=
  Matrix.of fun z i => (observe Y (b z.1) * project H z.1) z.2 i

def gauge (s : ℕ) (Y : Gauge H) : Gauge (Space s H) where
  J := Fin s → Option Y.J
  E b := Range Y b
  B b := direct Y b

lemma direct_mul (b : Fin s → Option Y.J) (x : Space s H → ℝ)
    (l : Fin s) (i : output Y (b l)) :
    (direct Y b *ᵥ x) ⟨l,i⟩ = (observe Y (b l) *ᵥ part x l) i := by
  change ((observe Y (b l) * project H l) *ᵥ x) i = _
  rw [← mulVec_mulVec,project_mul]

lemma direct_sq (b : Fin s → Option Y.J) (x : Space s H → ℝ) :
    vnorm (direct Y b *ᵥ x) ^ 2 = ∑ l, vnorm (observe Y (b l) *ᵥ part x l) ^ 2 := by
  simp only [vnorm_sq,dotProduct,Fintype.sum_sigma,direct_mul]

lemma gauge_bound (s : ℕ) (hr : 1 ≤ R) (hy : ∀ j, Bound (Y.B j) R) :
    ∀ b, Bound ((gauge s Y).B b) R := by
  intro (b : Fin s → Option Y.J) x
  have hp := zero_le_one.trans hr
  apply le_of_sq_le_sq _ (mul_nonneg hp (vnorm_nn _))
  change vnorm (direct Y b *ᵥ x)^2 ≤ _
  rw [direct_sq,mul_pow,space_sq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg R))
  rw [Finset.mul_sum]
  refine sum_le_sum fun l _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (vnorm_nn _) (observed_bound hr hy (b l) _) _

lemma gauge_parts {x : Space s H → ℝ} (hx : (gauge s Y).adm x) :
    (∑ l, gaugeValue Y (part x l)^2) ≤ 1 := by
  choose b hb using fun l => value_eq Y (part x l)
  have h : vnorm (direct Y b *ᵥ x) ≤ 1 := hx.2 b
  have hh := pow_le_one₀ (vnorm_nn _) h (n := 2)
  rw [direct_sq] at hh
  simpa only [hb] using hh

lemma gauge_pad (hs : 0 < (s:ℝ)) {p : Fin s → H → ℝ} (hp : ∀ l, Y.adm (p l)) :
    (gauge s Y).adm (pad p) := by
  refine ⟨(pad_unit hs (fun l => (hp l).1)).le,?_⟩
  intro (b : Fin s → Option Y.J)
  apply le_of_sq_le_sq _ zero_le_one
  change vnorm (direct Y b *ᵥ pad p)^2 ≤ _
  rw [direct_sq,one_pow]
  refine le_trans ?_ (interval_norm hs).le
  refine sum_le_sum fun l _ => pow_le_pow_left₀ (vnorm_nn _) ?_ _
  rw [part_pad,mulVec_smul,vnorm_scale,abs_of_pos (interval_pos hs)]
  exact mul_le_of_le_one_right (interval_pos hs).le
    ((observed_value _ _ _).trans (adm_iff.mp (hp l)))

end Bundle
end LogRank.ScaleTransfer.Coord
