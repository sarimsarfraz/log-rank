module
public import LogRank.SongMixed.Moments

/-! A pointwise bound on the product of the two list traces. -/
@[expose] public section
noncomputable section
namespace LogRank.SongZhang.Mix
open Entropy PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X Y Ω Ψ ι : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω] [Fintype Ψ]
  [Fintype X] [Fintype Y] {V : ℝ} {σ : ι → ℝ}

private lemma bounded_trace {B : Mat ι} (hb : Bounds σ V B) : B.trace^2 ≤ 4 := by
  have he := hb.dual 1 (fun v => by rw [one_mulVec])
  rw [one_mul] at he
  nlinarith [abs_nonneg B.trace,sq_abs B.trace]

private lemma traces {B C : Mat ι} (hb : Bounds σ V B) (hc : Bounds σ V C) (a b : ℝ) :
    B.trace * C.trace ≤ a*b + 1/125 + 251*((a-B.trace)^2 + (b-C.trace)^2) := by
  linarith only [bounded_trace hb,bounded_trace hc,
    sq_nonneg (500*(a-B.trace) + C.trace),sq_nonneg (500*(b-C.trace) + B.trace),
    sq_nonneg ((a-B.trace) + (b-C.trace)),sq_nonneg (a-B.trace),sq_nonneg (b-C.trace)]

omit [DecidableEq ι] in
private lemma pair_bound (hσ : ∀ i, 0 < σ i) {s : ℝ} (hs : s^2 = 1) (a b : ι → ℝ) :
    -(s * pair σ a b) ≤ weight σ a + weight σ b := by
  simp only [pair,weight,mul_sum,← sum_neg_distrib,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [div_eq_mul_inv,div_eq_mul_inv,← add_mul,← mul_assoc,← neg_mul]
  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (hσ i).le)
  have he : (s*a i)^2 = (a i)^2 := by rw [mul_pow,hs,one_mul]
  nlinarith only [he,sq_nonneg (s*a i + b i),sq_nonneg (a i),sq_nonneg (b i)]

omit [DecidableEq ι] in
private lemma cross_bound (R S : Mat ι) :
    -(2 * cross R S) ≤ hs2 R + hs2 S := by
  unfold hs2
  rw [sum_comm (f := fun i j => (S i j)^2)]
  simp only [cross,mul_sum,← sum_neg_distrib,← sum_add_distrib]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => by
    nlinarith only [sq_nonneg (R i j + S j i)]

omit [DecidableEq ι] in
private lemma feature_bound (hV : 0 < V) (N : ι → Mat ι) (v b : ι → ℝ) :
    2 * (feature N v ⬝ᵥ b) ≤
      2 * (center N ⬝ᵥ b) + defect N v / V + V * (b ⬝ᵥ b) := by
  simp only [dotProduct,defect,sum_div,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← sub_le_iff_le_add,← sub_le_iff_le_add',le_div_iff₀ hV]
  nlinarith only [sq_nonneg (feature N v i - center N i - V * b i)]

namespace Test

def localCost (D : Test Ω ι) (σ : ι → ℝ) (V : ℝ) (w : Ω) (v : ι → ℝ) : ℝ :=
  251 * (quad (D.B w) v - (D.B w).trace)^2 +
    weight σ (v ᵥ* D.B w) + hs2 (blend (D.N w) v) +
    defect (D.N w) v / V + V * ((v ᵥ* D.B w) ⬝ᵥ (v ᵥ* D.B w))

def expense (D : Test Ω ι) (E : Test Ψ ι) (σ : ι → ℝ) (V : ℝ) (w : Ω) (r : Ψ) : ℝ :=
  D.localCost σ V w (E.vec r) + 2 * (center (D.N w) ⬝ᵥ (D.vec w ᵥ* E.B r))

theorem pointwise {D : Test Ω ι} {E : Test Ψ ι}
    {u : X → ι → ℝ} {v : Y → ι → ℝ} (hD : D.Tied u σ) (hE : E.Tied v σ)
    (gD : D.Good σ V) (gE : E.Good σ V)
    (hV : 0 < V) (hσ : ∀ i, 0 < σ i) (hs : ∀ x y, (point σ u x ⬝ᵥ v y)^2 = 1)
    (w : Ω) (r : Ψ) :
    (D.B w).trace * (E.B r).trace ≤ 1/125 + D.expense E σ V w r + E.expense D σ V r w := by
  obtain ⟨s,hs₁,he⟩ := identity hD hE hσ hs w r
  have ht := traces (gD.bounds w) (gE.bounds r) (quad (D.B w) (E.vec r))
    (quad (E.B r) (D.vec w))
  have hp := pair_bound hσ hs₁ (E.vec r ᵥ* D.B w) (D.vec w ᵥ* E.B r)
  have hc := cross_bound (blend (D.N w) (E.vec r)) (blend (E.N r) (D.vec w))
  have hd := feature_bound hV (D.N w) (E.vec r) (D.vec w ᵥ* E.B r)
  have hf := feature_bound hV (E.N r) (D.vec w) (E.vec r ᵥ* D.B w)
  unfold expense localCost
  linarith only [he,ht,hp,hc,hd,hf]

end Test
end LogRank.SongZhang.Mix
