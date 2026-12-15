module
public import LogRank.TangentArity.Increment

/-!
# Matrix formulation of the one-step inverse theorem

Here the concentration tests are symmetric real contractions, the
covariance hypothesis is a matrix inequality, and each output marginal
is the ordinary partial trace of the pushed-forward covariance.
-/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

variable {X U : Type} [Fintype X] [Fintype U] {μ : Law X}
  {K e L : ℝ} {a : Signal μ U}

lemma scalar_iff_symmetric {v : X → U → ℝ} :
    Scalar μ K e v ↔ ∀ B : Mat U, Bᵀ = B → Small B →
      Tails μ K e (fun x => quad B (v x)) := by
  refine ⟨fun h B _ => h B,fun h B hb => ?_⟩
  let A := (1/2:ℝ) • (B+Bᵀ)
  have hA : Aᵀ = A := by
    rw [show A = (1/2:ℝ) • (B+Bᵀ) from rfl,transpose_smul,transpose_add,
      transpose_transpose,add_comm]
  have hB := Op.of_small hb
  have hS : Small A := (((hB.add hB.transpose).scale
    (by norm_num : (0:ℝ) ≤ 1/2)).mono (by norm_num : (1/2:ℝ)*(1+1) ≤ 1)).small
  have hq (w : U → ℝ) : quad A w = quad B w := by
    have ht : quad Bᵀ w = quad B w := by
      rw [quad,quad,mv_dot B,dotProduct_comm]
    rw [show A = (1/2:ℝ) • (B+Bᵀ) from rfl,quad_smul,quad_plus,ht]
    ring
  simpa only [hq] using h A hA hS

lemma isotropic_iff_matrix [DecidableEq U] :
    a.ensemble.Isotropic L ↔
      ((L / (Fintype.card U:ℝ)) • (1:Mat U) - a.ensemble.state.A).PosSemidef := by
  constructor
  · intro h
    refine Dom.psd ?_ (symm_of_psd a.ensemble.state.psd) (by rw [transpose_smul,transpose_one])
    intro v
    rw [quad_smul,quad_one,div_mul_eq_mul_div]
    exact a.ensemble.iso_quad h v
  · intro h F hF
    rw [Ensemble.mean_test,trace_mul_comm]
    have ht := (Dom.of_psd h).pair hF
    rwa [Matrix.smul_mul,one_mul,trace_smul,smul_eq_mul,div_mul_eq_mul_div] at ht

variable {J : Type} [Fintype J] [DecidableEq J] {W : J → Type} [∀ i, Fintype (W i)]

/-- Tracing over every coordinate other than `i`. -/
def slotMarginal (A : Mat (∀ i, W i)) (i : J) : Mat (W i) :=
  Matrix.of fun s t => ∑ w : ∀ j : {j // j ≠ i}, W j.val,
    A ((Equiv.piSplitAt i W).symm (s,w)) ((Equiv.piSplitAt i W).symm (t,w))

open Prune Cut

lemma slotMarginal_push (a : Signal μ U) (F : Matrix (∀ i, W i) U ℝ) (i : J) :
    slotMarginal (F * a.ensemble.state.A * Fᵀ) i = front a (face F i) := by
  change slotMarginal (F * (∑ x, μ x • projector (a.v x)) * Fᵀ) i = _
  simp only [projector,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
    mul_vecMulVec,vecMulVec_mul,vecMul_transpose]
  ext s t
  simp only [slotMarginal,of_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    vecMulVec_apply,front,Cut.block,face,← mulVec_mulVec,Matrix.mul_apply,transpose_apply,asMat,
    push_apply,Finset.mul_sum]
  rw [sum_comm]


lemma marginal_iff [∀ i, DecidableEq (W i)] {F : Matrix (∀ i, W i) U ℝ} (i : J) :
    (L • (1:Mat (W i)) - slotMarginal (F * a.ensemble.state.A * Fᵀ) i).PosSemidef ↔
    ∀ z : W i → ℝ, μ.E (fun x => vnorm (contract i z (F *ᵥ a.v x))^2) ≤ L * vnorm z^2 := by
  rw [slotMarginal_push]
  have h : Dom (front a (face F i)) (L • (1:Mat (W i))) ↔
      ∀ z : W i → ℝ, μ.E (fun x => vnorm (contract i z (F *ᵥ a.v x))^2) ≤ L * vnorm z^2 := by
    simp only [Dom,face_estimate,quad_smul,quad_one,vnorm_sq]
  exact ⟨fun t => h.mp (Dom.of_psd t),fun t => (h.mpr t).psd
    (symm_of_psd (front_psd _ _)) (by rw [transpose_smul,transpose_one])⟩


/-- A large final entropy increment forces a product witness of polynomial
arity, with the matrix inequalities stated on the original law. -/
theorem inverse_matrix :
    ∃ B H : ℕ, 1 ≤ B ∧ 1 ≤ H ∧
    ∀ {X U : Type} [Fintype X] [Fintype U] [DecidableEq U] {μ : Law X}
      (a : Signal μ U) {K D e : ℝ} {m : ℕ},
      0 < K → 1 ≤ D → 0 < e → e ≤ 1/10 →
      (2+D/e)^H + log (2+(D+1)*log K) ≤ log (m:ℝ) →
      ((2+D/e)*log (m:ℝ))^H ≤ log K →
      K^(e/2000) ≤ (Fintype.card U:ℝ) → (Fintype.card U:ℝ) ≤ K^D →
      ((2 / (Fintype.card U:ℝ)) • (1:Mat U) - a.ensemble.state.A).PosSemidef →
      (∀ j : ℕ, 1 ≤ j → j ≤ 2*⌈(m:ℝ)^((2+D/e)^B)⌉₊ →
        ∀ T : Mat (Fin j → U), Tᵀ = T → Small T →
          Tails μ K e (fun x => quad T ((a.copies j).v x))) →
      1.3*log (m:ℝ) ≤ a.H + (a.copies (m-1)).H - (a.copies m).H →
      ∃ (q : ℕ) (W : Fin q → Type) (_ : ∀ i, Fintype (W i))
        (F : Matrix (∀ i, W i) U ℝ),
        2 ≤ q ∧ (q:ℝ) ≤ (2+D/e)^B ∧
        (∀ i, Fintype.card (W i) ≤ Fintype.card U ^ ⌈(m:ℝ)^((2+D/e)^B)⌉₊) ∧
        Small F ∧
        (∀ i, (K^(-e/10^5) • (1:Mat (W i)) -
          slotMarginal (F * a.ensemble.state.A * Fᵀ) i).PosSemidef) ∧
        exp (-(K^(e/5))) ≤ μ.prob (fun x => ∃ b : ∀ i, W i → ℝ,
          (∀ i, vnorm (b i) ≤ 1) ∧ 1/(m:ℝ)^(q^1200) ≤ |(F *ᵥ a.v x) ⬝ᵥ product b|) := by
  obtain ⟨B,H,hB,hH,h⟩ := inverse_increment
  refine ⟨B,H,hB,hH,?_⟩
  intro X U _ _ _ μ a K D e m hK hD he he' hm hk hd hd' hi hs hg
  obtain ⟨q,W,fw,F,hq,hq',hw,hf,hmarg,hp⟩ := h a hK hD he he' hm hk hd hd'
    (isotropic_iff_matrix.mpr hi) (fun j hj hj' => scalar_iff_symmetric.mpr (hs j hj hj')) hg
  exact ⟨q,W,fw,F,hq,hq',hw,hf,fun i => (marginal_iff i).mpr (hmarg i),hp⟩

end LogRank.TangentArity

#print axioms LogRank.TangentArity.inverse_matrix
