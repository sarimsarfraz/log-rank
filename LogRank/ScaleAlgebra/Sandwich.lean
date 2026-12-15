module

public import LogRank.ScaleAlgebra.Comparison

/-!
# Weighted Cauchy inequality for a positive tensor density
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

open scoped ComplexOrder

variable {I J : Type} [Fintype I] [Fintype J]
variable {R : Mat (I × J)} {E X : Mat I} {F Y : Mat J}

/-- The squared Frobenius norm of the symmetric sandwich with weight `E`,
written without square roots so that it is visibly continuous at singular weights. -/
def cost (E X : Mat I) : ℝ := (E * X * E * X).trace

lemma cost_comm (E X : Mat I) : cost E X = cost X E := by
  rw [cost,cost,trace_mul_comm]
  simp only [Matrix.mul_assoc]

lemma cost_transport (A : Mat I) (B : Mat J) (P : Matrix J I ℝ) :
    cost A (Pᵀ * B * P) = cost B (P * A * Pᵀ) := by
  rw [cost_comm B]
  simp only [cost,Matrix.mul_assoc]
  rw [trace_mul_comm P]
  simp only [Matrix.mul_assoc]

lemma close_zero {f : ℝ → ℝ} (c : ℝ) (hf : Continuous f)
    (h : ∀ t : ℝ, 0 < t → c ≤ f t) : c ≤ f 0 := by
  have hk : Set.Ioi 0 ⊆ {t | c ≤ f t} := fun t ht => h t ht
  have hh := closure_minimal hk (isClosed_le continuous_const hf)
  rw [closure_Ioi] at hh
  exact hh (show (0:ℝ) ∈ Set.Ici 0 from le_rfl)

variable [DecidableEq I] [DecidableEq J]

lemma cost_fnorm (he : E.PosSemidef) (hx : X.PosSemidef) :
    cost E X = fnorm (root he * X * root he) ^ 2 := by
  rw [fnorm_sq,hs2_trace,transpose_mul,transpose_mul,root_symm,symm_of_psd hx,cost]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm (root he)]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ (root he) (root he),root_mul,
    Matrix.mul_assoc _ (root he) (root he),root_mul,trace_mul_comm _ E]
  simp only [Matrix.mul_assoc]

lemma cost_nonneg (he : E.PosSemidef) (hx : X.PosSemidef) : 0 ≤ cost E X := by
  rw [cost_fnorm he hx]
  exact sq_nonneg _

lemma restore (he : E.PosDef) (X : Mat I) :
    ((root he.posSemidef)⁻¹)ᵀ * (root he.posSemidef * X * root he.posSemidef) *
      (root he.posSemidef)⁻¹ = X := by
  rw [inv_symm (root_pd he),← Matrix.mul_assoc,← Matrix.mul_assoc,
    left_inv (root_pd he),Matrix.one_mul,Matrix.mul_assoc,right_inv (root_pd he),Matrix.mul_one]

lemma inv_root_act (he : E.PosDef) :
    (root he.posSemidef)⁻¹ * E = root he.posSemidef := by
  calc
    _ = (root he.posSemidef)⁻¹ * (root he.posSemidef * root he.posSemidef) := by rw [root_mul]
    _ = _ := by rw [← Matrix.mul_assoc,left_inv (root_pd he),Matrix.one_mul]

lemma inv_root_act' (he : E.PosDef) :
    E * ((root he.posSemidef)⁻¹)ᵀ = root he.posSemidef := by
  have ht := congrArg Matrix.transpose (inv_root_act he)
  rwa [transpose_mul,pd_symm he,root_symm] at ht

lemma inv_root_upper (he : E.PosDef) {A : Mat I} (ha : Dom A (E * E)) (hx : X.PosSemidef) :
    ip (((root he.posSemidef)⁻¹)ᵀ * X * (root he.posSemidef)⁻¹) A ≤ ip X E := by
  let P := (root he.posSemidef)⁻¹
  rw [ip,ip,symm_of_psd (psd_compress hx P),symm_of_psd hx,trace_mul_comm]
  refine (ha.pair (psd_compress hx P)).trans_eq ?_
  change (E * E * (Pᵀ * X * P)).trace = _
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc E E Pᵀ,inv_root_act' he,
    trace_mul_comm _ P,← Matrix.mul_assoc,← Matrix.mul_assoc,
    inv_root_act he,root_mul,trace_mul_comm]

/-- Positive definite case. The normalized trace pairing has the two given
weights as supersolutions, so the positive comparison principle applies. -/
lemma sandwich_pd (hr : R.PosSemidef) (he : E.PosDef) (hf : F.PosDef)
    (ha : Dom (ptr (turn R)) (E * E)) (hb : Dom (ptr R) (F * F))
    (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    probe R X Y ^ 2 ≤ cost E X * cost F Y := by
  let P := (root he.posSemidef)⁻¹
  let Q := (root hf.posSemidef)⁻¹
  let S := (P ⊗ₖ Q) * R * (P ⊗ₖ Q)ᵀ
  have hs : S.PosSemidef := by
    simpa only [transpose_transpose] using psd_compress hr (P ⊗ₖ Q)ᵀ
  have hl (U : Mat I) (hu : U.PosSemidef) : probe S U F ≤ 1 * ip U E := by
    unfold S
    rw [probe_compress,inv_root_congr hf,probe_one,one_mul]
    exact inv_root_upper he ha hu
  have hk (V : Mat J) (hv : V.PosSemidef) : probe S E V ≤ 1 * ip V F := by
    unfold S
    rw [probe_compress,inv_root_congr he,probe_one_left,one_mul]
    exact inv_root_upper hf hb hv
  have hx' : (root he.posSemidef * X * root he.posSemidef).PosSemidef := by
    simpa only [root_symm] using psd_compress hx (root he.posSemidef)
  have hy' : (root hf.posSemidef * Y * root hf.posSemidef).PosSemidef := by
    simpa only [root_symm] using psd_compress hy (root hf.posSemidef)
  have h := compare_probe hs zero_le_one he hf hl hk hx' hy'
  unfold S at h
  rw [probe_compress,restore he,restore hf,one_mul] at h
  rw [cost_fnorm he.posSemidef hx,cost_fnorm hf.posSemidef hy,← mul_pow]
  exact pow_le_pow_left₀ (probe_nonneg hr hx hy) h _

lemma square_reg (he : E.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    Dom (E * E) ((t • (1 : Mat I) + E) * (t • (1 : Mat I) + E)) := by
  apply Dom.of_psd
  rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,← add_assoc _ (E * (t • 1)),add_sub_cancel_right]
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]
  exact (((PosSemidef.one.smul ht).smul ht).add (he.smul ht)).add (he.smul ht)

omit [DecidableEq I] [DecidableEq J] in
/-- Weighted Cauchy inequality, including singular marginal supports.
Only positive semidefinite test matrices are needed for the cut estimate. -/
theorem sandwich (hr : R.PosSemidef) (he : E.PosSemidef) (hf : F.PosSemidef)
    (ha : Dom (ptr (turn R)) (E * E)) (hb : Dom (ptr R) (F * F))
    (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    probe R X Y ^ 2 ≤ cost E X * cost F Y := by
  let f (t : ℝ) := cost (t • (1 : Mat I) + E) X * cost (t • (1 : Mat J) + F) Y
  have h (t : ℝ) (ht : 0 < t) : probe R X Y ^ 2 ≤ f t :=
    sandwich_pd hr ((PosDef.one.smul ht).add_posSemidef he)
      ((PosDef.one.smul ht).add_posSemidef hf) (ha.trans (square_reg he ht.le))
      (hb.trans (square_reg hf ht.le)) hx hy
  have hc : Continuous f := by unfold f cost; fun_prop
  simpa [f] using close_zero _ hc h

#print axioms sandwich

end LogRank.ScaleAlgebra
