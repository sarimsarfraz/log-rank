module
public import LogRank.SongZhang.Lists

/-! Converting the first minimization into an almost positive trace-one coefficient list. -/
@[expose] public section
noncomputable section
namespace LogRank.SongZhang.Gram
open Entropy PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {T ι : Type} [Fintype T] [Fintype ι] [DecidableEq ι]

namespace Model
variable (m : Model T ι)

lemma normalized {A : Mat ι} (hA : A.PosDef) (h : 0 < (A⁻¹).trace) :
    ∃ Z : Mat ι, Z.PosSemidef ∧ Z.trace = 1 ∧
      ∑ i, quad A (Z i) = ((A⁻¹).trace)⁻¹ := by
  let Z := ((A⁻¹).trace)⁻¹ • A⁻¹
  have hZ : Z.PosSemidef := hA.inv.posSemidef.smul (inv_nonneg.mpr h.le)
  have he : Z * A * Zᵀ = ((A⁻¹).trace)⁻¹ • Z := by
    rw [symm_of_psd hZ]
    conv_lhs => lhs; lhs; unfold Z
    rw [Matrix.smul_mul,left_inv hA,Matrix.smul_mul,Matrix.one_mul]
  have ht : Z.trace = 1 := by
    unfold Z
    rw [trace_smul,smul_eq_mul,inv_mul_cancel₀ h.ne']
  have hg : (Z * A * Zᵀ).trace = ∑ i, quad A (Z i) := by
    change (form Z A).trace = _
    exact sum_congr rfl fun i _ => form_entry Z A i i
  refine ⟨Z,hZ,ht,?_⟩
  rw [← hg,he,trace_smul,ht,smul_eq_mul,mul_one]

lemma fit (h : 0 < ((m.F 1)⁻¹).trace) :
    ∃ (Z : Mat ι) (c : Matrix ι T ℝ), Z.PosSemidef ∧ Z.trace = 1 ∧
      (∑ i, quad m.W (Z i)) ≤ (((m.F 1)⁻¹).trace)⁻¹ ∧
      m.k * (∑ i, quad (pwr (form m.a m.W) 2) (c i)) ≤ (((m.F 1)⁻¹).trace)⁻¹ ∧
      (∑ i, quad m.R ((Z - linearList m.a c) i)) ≤ (((m.F 1)⁻¹).trace)⁻¹ := by
  obtain ⟨Z,hz,ht,he⟩ := normalized (m.pd 1) h
  choose c hc using fun i => m.attain 0 (Z i)
  let C := Matrix.of c
  have nc (i) : 0 ≤ m.k * quad (pwr (form m.a m.W) 2) (c i) :=
    mul_nonneg m.kpos.le (quad_nonneg (pwr_psd (form_psd _ m.hw.posSemidef) _) _)
  have nd (i) : 0 ≤ m.k^2 * quad (pwr (form m.a m.W) 3) (c i) :=
    mul_nonneg (sq_nonneg _) (quad_nonneg (pwr_psd (form_psd _ m.hw.posSemidef) _) _)
  have ne (i) := quad_nonneg m.hr.posSemidef (Z i - linear m.a (c i))
  have nw (i) := quad_nonneg m.hw.posSemidef (Z i)
  simp only [objective_eq,start] at hc
  refine ⟨Z,C,hz,ht,?_,?_,?_⟩ <;> rw [← he]
  · exact sum_le_sum fun i _ => by
      rw [hc]
      exact le_trans (le_add_of_nonneg_right (add_nonneg (nc i) (nd i)))
        (le_add_of_nonneg_right (mul_nonneg m.Mpos.le (ne i)))
  · rw [Finset.mul_sum]
    exact sum_le_sum fun i _ => by
      change m.k * quad _ (c i) ≤ _
      rw [hc]
      linarith [nw i,nd i,mul_nonneg m.Mpos.le (ne i)]
  · refine sum_le_sum fun i _ => ?_
    change quad _ (Z i - linearList m.a C i) ≤ _
    rw [list_linear]
    change quad _ (Z i - linear m.a (c i)) ≤ _
    rw [hc]
    exact le_trans (le_mul_of_one_le_left (ne i) m.hM)
      (le_add_of_nonneg_left (add_nonneg (nw i) (add_nonneg (nc i) (nd i))))

lemma caps (σ : ι → ℝ) (J : Mat ι) (hR : m.R = diagInv σ * diagInv σ)
    (hJ : Dom J m.W) (hd : Dom m.R ((Fintype.card ι : ℝ) • m.W))
    (h : 0 < ((m.F 1)⁻¹).trace) :
    ∃ (Z : Mat ι) (c : Matrix ι T ℝ), Z.PosSemidef ∧ Z.trace = 1 ∧
      let z := ((m.F 1)⁻¹).trace
      let B := linearList m.a c
      let A := squareList m.a c
      hs2 B ≤ 4*z⁻¹ ∧ hs2 (B * diagInv σ) ≤ (2*Fintype.card ι + 2)*z⁻¹ ∧
      hs2 ((Z-B) * diagInv σ) ≤ z⁻¹ ∧
      m.k * (∑ i, (A i * J * A i).trace) ≤ z⁻¹ := by
  obtain ⟨Z,c,hz,ht,hw,hk,hr⟩ := m.fit h
  let B := linearList m.a c
  let z := ((m.F 1)⁻¹).trace
  have g (A : Mat ι) : hs2 A ≤ ∑ i, quad m.R (A i) := by
    rw [hs_rows]
    exact sum_le_sum fun i _ => (quad_one _).symm.trans_le (m.rmin _)
  have hZ : hs2 Z ≤ z⁻¹ := by
    rw [hs_rows]
    exact le_trans (sum_le_sum fun i _ => (quad_one _).symm.trans_le (m.wmin _)) hw
  have hB : hs2 (Z-B) ≤ z⁻¹ := (g _).trans hr
  have he : hs2 ((Z-B) * diagInv σ) ≤ z⁻¹ := by
    rw [weight_rows,← hR]
    exact hr
  have hD : hs2 (Z * diagInv σ) ≤ (Fintype.card ι:ℝ) * z⁻¹ := by
    rw [weight_rows,← hR]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _))
    rw [Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← quad_smul]
    exact hd _
  refine ⟨Z,c,hz,ht,?_,?_,he,?_⟩
  · change hs2 B ≤ 4*z⁻¹
    linarith only [hZ,hB,near_est Z B]
  · change hs2 (B * diagInv σ) ≤ (2*Fintype.card ι + 2)*z⁻¹
    rw [Matrix.sub_mul] at he
    linarith only [hD,he,near_est (Z * diagInv σ) (B * diagInv σ)]
  · exact le_trans (mul_le_mul_of_nonneg_left
      (sum_le_sum fun i _ => list_bound m.a c i m.hw.posSemidef m.wmin hJ) m.kpos.le) hk

end Model
end LogRank.SongZhang.Gram
