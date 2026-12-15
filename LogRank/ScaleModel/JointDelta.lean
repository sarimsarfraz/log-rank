module
public import LogRank.ScaleModel.FrozenPair

/-! Comparison of the old and refreshed residual tests. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate


open ScaleCuts

namespace Channel
variable {I X Z V : Type} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Z] [Fintype V]
  {p : ℕ} {μ : Law X} {P S B D a R : ℝ}
  {T : I → Channel Z p}
  {u : X → ∀ i, (T i).Low → ℂ} {w : X → ∀ i, (T i).H → ℂ}
  {v : ∀ i, (T i).H → ℂ} {c : (∀ i, (T i).Low) → ℂ}

def delta (T : I → Channel Z p) (c : (∀ i, (T i).Low) → ℂ)
    (v : ∀ i, (T i).H → ℂ) (u : ∀ i, (T i).Low → ℂ) (w : ∀ i, (T i).H → ℂ) :=
  product (fun i => (T i).output (u i) (w i)) - ∑ i, paired T c v w i

omit [Fintype Z] in
lemma delta_eq (T : I → Channel Z p) (c : (∀ i, (T i).Low) → ℂ)
    (v : ∀ i, (T i).H → ℂ) (u : ∀ i, (T i).Low → ℂ) (w : ∀ i, (T i).H → ℂ) :
    opC (joint T) (pair (product w) (product u) - ∑ i, pair (mixedWord i w v) c) =
      delta T c v u w := by
  rw [opC_sub,joint_applyC,delta]
  exact congrArg (_ - ·) (Matrix.mulVec_sum _ _ _)

lemma delta_norm (hA : ∀ i, Op (T i).matrix D)
    {u : ∀ i, (T i).Low → ℂ} {w : ∀ i, (T i).H → ℂ}
    (hu : ∀ i, cnorm (u i) ≤ 1) (hw : ∀ i, cnorm (w i) ≤ 1)
    (hv : ∀ i, cnorm (v i) ≤ 1) (hc : cnorm c ≤ 1) :
    cnorm (delta T c v u w) ≤ D^Fintype.card I * (1+Fintype.card I) := by
  rw [← delta_eq]
  apply (joint_op hA).lift.eval
  refine (cnorm_sub _ _).trans (add_le_add ?_ ((cnorm_sum _ _).trans ?_))
  · rw [cnorm_pair]
    exact (mul_le_of_le_one_right (cnorm_nn _) (cproduct_unit hu)).trans (cproduct_unit hw)
  · rw [← card_univ,← mul_one (↑(#(univ : Finset I)):ℝ),← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro i _
    rw [cnorm_pair]
    exact (mul_le_of_le_one_right (cnorm_nn _) hc).trans (mixedWord_unit hw hv i)

def adjusted (T : I → Channel Z p) (μ : Law X) (u : X → ∀ i, (T i).Low → ℂ)
    (w : X → ∀ i, (T i).H → ℂ) (x : X) :=
  remainder (fun i => cmean μ (values T u w i)) (fun i => values T u w i x)
    (fun i => kept T μ u w i x)

lemma delta_gap (hA : ∀ i, Op (T i).matrix D)
    (hu : ∀ x, 0 < μ x → ∀ i, (T i).tested P S B (u x i))
    (hw : ∀ i, CBdd μ (fun x => w x i) 1)
    (hs : ∀ i, CSpread μ (fun x => u x i) a)
    (hb : ∀ i, cnorm (v i) ≤ 1)
    (hv : ∀ i, cnorm (v i - cmean μ (fun x => w x i)) ≤ a)
    (hc : cnorm (c - cmean μ (fun x => product (u x))) ≤ a)
    (hB : 1 ≤ B) (ha : 0 ≤ a) (x : X) (hx : 0 < μ x) :
    cnorm (delta T c v (u x) (w x) - adjusted T μ u w x) ≤
      Fintype.card I * drift (Fintype.card I) D B a := by
  have he : delta T c v (u x) (w x) - adjusted T μ u w x =
      (∑ i, newPaired T μ u w x i) - ∑ i, paired T c v (w x) i := by
    unfold delta adjusted remainder newPaired values
    rw [sub_sub_sub_cancel_left]
  rw [he,cnorm_sub_comm,← sum_sub_distrib,← card_univ (α := I),← nsmul_eq_mul]
  exact (cnorm_sum _ _).trans (sum_le_card_nsmul _ _ _
    fun i _ => paired_gap hA hu hw hs hb hv hc hB ha x hx i)

lemma delta_pair (hA : ∀ i, Op (T i).matrix D)
    (hu : ∀ x, 0 < μ x → ∀ i, (T i).tested P S B (u x i))
    (hw : ∀ i, CBdd μ (fun x => w x i) 1)
    (hs : ∀ i, CSpread μ (fun x => u x i) a)
    (hb : ∀ i, cnorm (v i) ≤ 1)
    (hv : ∀ i, cnorm (v i - cmean μ (fun x => w x i)) ≤ a)
    (hc : cnorm (c - cmean μ (fun x => product (u x))) ≤ a)
    (hB : 1 ≤ B) (ha : 0 ≤ a)
    {z : X → V → ℝ} (hz : Bdd μ z 1)
    {L : Matrix V (RealSpace (I → Z)) ℝ} (hl : Op L R) :
    |μ.E (fun x => z x ⬝ᵥ L *ᵥ encode (delta T c v (u x) (w x))) -
      μ.E (fun x => z x ⬝ᵥ L *ᵥ encode (adjusted T μ u w x))| ≤
      R * (Fintype.card I * drift (Fintype.card I) D B a) := by
  apply pairing_error hz
  apply μ.E_le_of_forall_le
  intro x hx
  rw [← Matrix.mulVec_sub,← encode_sub]
  apply hl.eval
  rw [encode_norm]
  exact delta_gap hA hu hw hs hb hv hc hB ha x hx

end Channel
end LogRank.ScaleModel
