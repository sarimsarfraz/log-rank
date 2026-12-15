module
public import LogRank.TangentSeed.Metric

/-! A Pythagorean lower bound for the trace norm of a vertical stack. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentSeed
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower ScaleNuclear CubeJets ScaleAlgebra TangentAlgebra
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleModel
variable {U V W I : Type} [Fintype U] [Fintype V] [Fintype W] [Fintype I]

def joinRows (X : Matrix U V ℝ) (Y : Matrix W V ℝ) : Matrix (U ⊕ W) V ℝ :=
  Matrix.of (Sum.elim X Y)

omit [Fintype V] in
lemma join_gram (X A : Matrix U V ℝ) (Y B : Matrix W V ℝ) :
    (joinRows X Y)ᵀ * joinRows A B = Xᵀ * A + Yᵀ * B := by
  ext i j
  simp only [Matrix.mul_apply,Fintype.sum_sum_type,Matrix.add_apply]
  rfl

lemma join_ip (X A : Matrix U V ℝ) (Y B : Matrix W V ℝ) :
    ip (joinRows X Y) (joinRows A B) = ip X A + ip Y B := by
  rw [ip,join_gram,trace_add,ip,ip]

lemma join_op {A : Matrix U V ℝ} {B : Matrix W V ℝ} (ha : Small A) (hb : Small B)
    (a b : ℝ) : Op (joinRows (a • A) (b • B)) (√(a^2+b^2)) := by
  refine ⟨sqrt_nonneg _,fun v => ?_⟩
  apply le_of_sq_le_sq _ (mul_nonneg (sqrt_nonneg _) (vnorm_nn _))
  rw [vnorm_sq,← quad_gram,join_gram,quad_plus,quad_gram,quad_gram,
    ← vnorm_sq,← vnorm_sq,smul_mulVec,smul_mulVec,vnorm_scale,vnorm_scale,
    mul_pow,mul_pow,mul_pow,sq_abs,sq_abs,sq_sqrt (by positivity),add_mul,
    vnorm_sq,vnorm_sq,vnorm_sq]
  exact add_le_add (mul_le_mul_of_nonneg_left (ha v) (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (hb v) (sq_nonneg _))

theorem nuclear_join (X : Matrix U V ℝ) (Y : Matrix W V ℝ) :
    nuclear X ^ 2 + nuclear Y ^ 2 ≤ nuclear (joinRows X Y) ^ 2 := by
  let r := nuclear X ^ 2 + nuclear Y ^ 2
  have hr : 0 ≤ r := by unfold r; positivity
  rcases hr.eq_or_lt with h|h
  · exact h.ge.trans (sq_nonneg _)
  obtain ⟨A,ha,he⟩ := ScaleNuclear.polar X
  obtain ⟨B,hb,hf⟩ := ScaleNuclear.polar Y
  have ht := op_dual (join_op ha hb (nuclear X) (nuclear Y)) (sqrt_pos_of_pos h) (joinRows X Y)
  rw [join_ip,ip_scale,ip_scale,ip_comm A,ip_comm B,he,hf,← sq,← sq] at ht
  have hs : √r ≤ nuclear (joinRows X Y) := by
    apply le_of_mul_le_mul_left _ (sqrt_pos_of_pos h)
    rw [mul_self_sqrt hr]
    exact ht
  exact (sq_sqrt hr).symm.le.trans (pow_le_pow_left₀ (sqrt_nonneg _) hs _)

theorem nuclear_dom {X : Matrix U V ℝ} {Y : Matrix W V ℝ}
    (h : Dom (Xᵀ*X) (Yᵀ*Y)) : nuclear X ≤ nuclear Y := by
  simpa only [transpose_one,Matrix.mul_one] using product_le h (1 : Mat V)

theorem nuclear_energy {X : Matrix U V ℝ} {Y : Matrix W V ℝ} {Z : Matrix I V ℝ}
    (h : Dom (Xᵀ*X + Yᵀ*Y) (Zᵀ*Z)) : nuclear X^2 + nuclear Y^2 ≤ nuclear Z^2 := by
  refine (nuclear_join X Y).trans (pow_le_pow_left₀ (ScaleNuclear.nonneg _) (nuclear_dom ?_) _)
  rwa [join_gram]

theorem energy_weighted {X : Matrix U V ℝ} {Y : Matrix W V ℝ} {Z : Matrix I V ℝ}
    {s : ℝ} (hs : 0 ≤ s) (h : Dom (Xᵀ*X + s • (Yᵀ*Y)) (Zᵀ*Z)) (P : Mat V) :
    nuclear (X*P)^2 + s*nuclear (Y*P)^2 ≤ nuclear (Z*P)^2 := by
  have he : Dom ((X*P)ᵀ*(X*P) + (√s • (Y*P))ᵀ * (√s • (Y*P))) ((Z*P)ᵀ*(Z*P)) := by
    simpa only [transpose_mul,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      mul_self_sqrt hs,Matrix.add_mul,Matrix.mul_add,Matrix.mul_assoc] using h.compress P
  have hx := nuclear_energy he
  rwa [ScaleNuclear.scale,abs_of_nonneg (sqrt_nonneg _),mul_pow,sq_sqrt hs] at hx

end LogRank.TangentSeed
