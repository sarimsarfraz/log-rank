module
public import LogRank.TangentArity.Contract
public import LogRank.TangentArity.Simultaneous

/-!
# Uniform approximants at one choice of companion inputs

The clipped map is chosen before any test of the complementary output.
The error of the discarded window is then controlled for every such test.
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker


variable {W I V X Y : Type} [Fintype W] [Fintype I] [Fintype V] [Fintype X] [Fintype Y]
  [DecidableEq W] [DecidableEq I] {μ : Law X} {a : Signal μ V}
  {T T' : Matrix ((I × W) × Y) V ℝ} {M : Mat I} {v : V → ℝ}
  {R L P δ : ℝ} {y : Y → ℝ} {F : Matrix (W × Y) I ℝ}

def Approximable (F : Matrix (W × Y) I ℝ) (R δ : ℝ) : Prop :=
  ∀ y, vnorm y ≤ 1 →
    ∃ G : Matrix W I ℝ, Op G R ∧ hs2 (contractY W y * F - G) ≤ 12*Fintype.card I*δ^2

def LinearBound (F : Matrix (W × Y) I ℝ) : Prop :=
  ∀ y, vnorm y ≤ 1 → hs2 (contractY W y * F) ≤ 9*Fintype.card I

omit [DecidableEq I] in
lemma linear_bound (h : Op (block T v) 3) (hm : Op M 1) :
    LinearBound (response (restore (Fintype.card I) T) v * M) := by
  intro y hy
  rw [← Matrix.mul_assoc]
  refine (hm.hs_right _).trans ?_
  rw [one_pow,one_mul,contract_norm _ _ (by positivity),mul_comm (9:ℝ)]
  rw [vnorm_sq]
  refine mul_le_mul_of_nonneg_left ((h.quad y).trans ?_) (by positivity)
  linarith only [(vnorm_iff zero_le_one).mp hy]

omit [DecidableEq I] in
lemma discard_error (h : Op (block T v - block T' v) (2*δ)) (hm : Op M 1)
    (hy : vnorm y ≤ 1) :
    let d := (Fintype.card I:ℝ)
    hs2 (contractY W y * (response (restore d T) v * M - response (restore d T') v * M)) ≤
      4*d*δ^2 := by
  dsimp only
  rw [← Matrix.sub_mul,← Matrix.mul_assoc]
  refine (hm.hs_right _).trans ?_
  rw [one_pow,one_mul,Matrix.mul_sub]
  have he := h.quad y
  rw [sub_mulVec,← vnorm_sq] at he
  have hv := (vnorm_iff zero_le_one).mp hy
  have hn : vnorm (block T v *ᵥ y - block T' v *ᵥ y)^2 ≤ 4*δ^2 :=
    he.trans (by nlinarith only [mul_le_mul_of_nonneg_left hv (sq_nonneg (2*δ))])
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hn
    (by positivity : 0 ≤ (Fintype.card I:ℝ))).trans_eq (by ring))
  simp only [hs2,vnorm_sq,dot_sq,Fintype.sum_prod_type,Matrix.sub_apply,Pi.sub_apply,
    contract_entry,← mul_sub,mul_pow,sq_sqrt (Nat.cast_nonneg _),Finset.mul_sum]
  exact le_of_eq sum_comm

theorem approximate (h : Op (block T v - block T' v) (2*δ))
    (hg : let B := restore (Fintype.card I) T'
          hs2 (gram B v - baseline a B) ≤ Fintype.card I*δ^4)
    (hm : Op M 1)
    (hh : Dom (Mᵀ * baseline a (restore (Fintype.card I) T') * M) (L • (1:Mat I)))
    (hl : 0 ≤ L) (hr : 0 ≤ R) (hlr : 2*L ≤ R^2) :
    Approximable (response (restore (Fintype.card I) T) v * M) R δ := by
  let B := response (restore (Fintype.card I) T') v * M
  obtain ⟨G,hG,hg'⟩ := corrected hg hm hh hl hr hlr
  intro y hy
  let F := response (restore (Fintype.card I) T) v * M
  let C := contractY W y
  have hc := contract_op W hy
  refine ⟨C*G,hc.on_left hG,?_⟩
  have hi : hs2 (C * (B-G)) ≤ 2*Fintype.card I*δ^2 := by
    simpa only [one_pow,one_mul] using (hc.hs_left (B-G)).trans
      (mul_le_mul_of_nonneg_left hg' (sq_nonneg 1))
  have hj : hs2 (C * (F-B)) ≤ 4*Fintype.card I*δ^2 := discard_error h hm hy
  change hs2 (C*F-C*G) ≤ _
  rw [← Matrix.mul_sub,show F-G = F-B+(B-G) by abel,Matrix.mul_add]
  have hadd (P Q : Matrix W I ℝ) : hs2 (P+Q) ≤ 2*(hs2 P + hs2 Q) := by
    simp only [hs2,Matrix.add_apply,← sum_add_distrib,mul_sum]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
      by nlinarith only [sq_nonneg (P i j - Q i j)]
  refine le_trans (hadd _ _) ?_
  linarith only [hi,hj]

end LogRank.TangentArity.Cut
