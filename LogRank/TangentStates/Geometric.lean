module
public import LogRank.TangentStates.Spec
public import LogRank.SongZhang.Inverse

/-! The positive solution of C D C = A is contractive when A ≤ D. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {ι : Type} [Fintype ι] [DecidableEq ι] {D A C : Mat ι}

lemma solve (hd : D.PosDef) (ha : A.PosSemidef) :
    ∃ T : Mat ι, T.PosSemidef ∧ T * D * T = A := by
  let R := root hd.posSemidef
  have hr : R.PosDef := root_pd hd
  have hs : Rᵀ = R := root_symm _
  have hx : R * R = D := root_mul _
  let S := root (psd_compress ha R)
  have hy : S * S = R * A * R := by rw [show S*S = Rᵀ*A*R from root_mul _,hs]
  refine ⟨R⁻¹ * S * R⁻¹,?_,?_⟩
  · simpa only [inv_symm hr] using psd_compress (root_psd (psd_compress ha R)) R⁻¹
  · have hh : R⁻¹ * D * R⁻¹ = 1 := by rw [← hx,← Matrix.mul_assoc,left_inv hr,one_mul,right_inv hr]
    calc
      _ = R⁻¹ * S * (R⁻¹ * D * R⁻¹) * S * R⁻¹ := by simp only [Matrix.mul_assoc]
      _ = R⁻¹ * (S*S) * R⁻¹ := by rw [hh,mul_one,Matrix.mul_assoc R⁻¹ S S]
      _ = A := by rw [hy,← Matrix.mul_assoc,← Matrix.mul_assoc,left_inv hr,one_mul,
        Matrix.mul_assoc,right_inv hr,mul_one]

lemma solve_small (hd : D.PosDef) (hc : C.PosSemidef) (h : Dom (C * D * C) D) :
    Contractive C := by
  let e := frame hc.isHermitian
  let f := hc.isHermitian.eigenvalues
  have he : e.op f = C := spectral _
  apply of_dom_one hc
  rw [← he,← e.op_one]
  apply e.op_dom
  intro i
  have hp : 0 < quad D (e.U.col i) := by
    have hu : e.U.col i ≠ 0 := fun h0 => by
      have := e.col_unit i
      rw [h0,zero_dotProduct] at this
      exact zero_ne_one this
    simpa only [quad,star_trivial] using hd.dotProduct_mulVec_pos hu
  have hx : e.Uᵀ * (C * D * C) * e.U =
      diagonal f * (e.Uᵀ * D * e.U) * diagonal f := by
    rw [← he,← Matrix.mul_assoc,← Matrix.mul_assoc,e.act_op,Matrix.mul_assoc _ (e.op f),
      e.op_act]
    simp only [Matrix.mul_assoc]
  have hq := (h.compress e.U).entry i
  rw [hx,Matrix.mul_diagonal,Matrix.diagonal_mul,gram_entry] at hq
  by_contra! hbad
  have hg : 1 < f i * f i := one_lt_mul_of_lt_of_le hbad hbad.le
  nlinarith only [mul_lt_mul_of_pos_right hg hp,hq]

end LogRank.TangentStates
