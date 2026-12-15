module
public import LogRank.ScaleModel.Caps

/-! Orthogonal sums in one or two slots with square-root weights. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker


variable {I V X Z : Type} [Fintype I] [Fintype V] [Fintype X] [Fintype Z]
  {H U : I → Type} [∀ i, Fintype (H i)] [∀ i, Fintype (U i)] {D R L N : ℝ}

/-- Coordinate map from a direct sum. -/
def pick (H : I → Type) (i : I) : Matrix (H i) (Σ j, H j) ℝ :=
  (push (Sigma.mk i))ᵀ

lemma pick_op (H : I → Type) [∀ i, Fintype (H i)] (i : I) : Op (pick H i) 1 :=
  (Op.push sigma_mk_injective).transpose

lemma pick_apply (i : I) (v : (Σ j, H j) → ℝ) (a : H i) :
    (pick H i *ᵥ v) a = v ⟨i,a⟩ :=
  push_tr_apply _ _ _

/-- The natural concatenation of a family of scaled vectors. -/
def joinVec (r : I → ℝ) (v : ∀ i, H i → ℝ) (z : Σ i, H i) : ℝ :=
  r z.1 * v z.1 z.2

lemma pick_join (i : I) (r : I → ℝ) (v : ∀ i, H i → ℝ) :
    pick H i *ᵥ joinVec r v = r i • v i := funext fun _ => pick_apply _ _ _

lemma pick_join_scaled (i : I) (v : ∀ i, H i → ℝ) (hn : 0 < N) :
    (N • pick H i) *ᵥ joinVec (fun _ => N⁻¹) v = v i := by
  rw [smul_mulVec, pick_join, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]

lemma joinVec_norm (r : I → ℝ) (v : ∀ i, H i → ℝ) :
    vnorm (joinVec r v)^2 = ∑ i, (r i)^2 * vnorm (v i)^2 := by
  simp only [vnorm_sq, dot_sq, Fintype.sum_sigma, joinVec, mul_pow, Finset.mul_sum]

lemma joinVec_bound {r : I → ℝ} {v : ∀ i, H i → ℝ} (hr : ∑ i, (r i)^2 ≤ 1)
    (h : ∀ i, vnorm (v i) ≤ R) (hR : 0 ≤ R) :
    vnorm (joinVec r v) ≤ R := by
  rw [vnorm_iff hR, ← vnorm_sq, joinVec_norm]
  calc
    _ ≤ ∑ i, (r i)^2 * R^2 := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (vnorm_nn _) (h i) _) (sq_nonneg _)
    _ ≤ R^2 := by rw [← Finset.sum_mul]; exact mul_le_of_le_one_left (sq_nonneg _) hr

lemma joinVec_unit {v : ∀ i, H i → ℝ} (hN : 1 ≤ N) (hn : (Fintype.card I : ℝ) ≤ N)
    (h : ∀ i, vnorm (v i) ≤ 1) : vnorm (joinVec (fun _ => N⁻¹) v) ≤ 1 := by
  refine joinVec_bound ?_ h zero_le_one
  rw [sum_const, card_univ, nsmul_eq_mul, inv_pow, ← div_eq_mul_inv]
  exact (div_le_one (by positivity)).mpr (hn.trans (le_self_pow₀ hN (by decide)))

lemma pick_sum_sq (H : I → Type) [∀ i, Fintype (H i)] [DecidableEq V]
    (v : V × (Σ i, H i) → ℝ) :
    ∑ i, vnorm (((1 : Mat V) ⊗ₖ pick H i) *ᵥ v)^2 = vnorm v^2 := by
  have hv (i : I) (z : V) (a : H i) :
      (((1 : Mat V) ⊗ₖ pick H i) *ᵥ v) (z,a) = v (z,⟨i,a⟩) := by
    simp only [mulVec_apply, dotProduct, Matrix.row_apply, Fintype.sum_prod_type, kroneckerMap_apply,
      Matrix.one_apply, ite_mul, one_mul, zero_mul]
    rw [sum_eq_single z]
    · simp only [ite_true]
      exact pick_apply (H := H) i (fun j => v (z,j)) a
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  simp only [vnorm_sq, dot_sq, Fintype.sum_prod_type, Fintype.sum_sigma, hv]
  exact sum_comm

variable {r : I → ℝ}

lemma weighted_sum_op {A : ∀ i, Matrix Z (V × H i) ℝ} [DecidableEq V]
    (hr : ∑ i, (r i)^2 ≤ 1) (hR : 0 ≤ R) (ha : ∀ i, Op (A i) R) :
    Op (∑ i, r i • (A i * ((1 : Mat V) ⊗ₖ pick H i))) R := by
  refine ⟨hR, fun v => ?_⟩
  rw [sum_mulVec]
  let w := fun i => vnorm (((1 : Mat V) ⊗ₖ pick H i) *ᵥ v)
  calc
    _ ≤ ∑ i, vnorm ((r i • (A i * ((1 : Mat V) ⊗ₖ pick H i))) *ᵥ v) := vnorm_sum _ _
    _ ≤ ∑ i, R * (|r i| * w i) := by
      refine sum_le_sum fun i _ => ?_
      rw [smul_mulVec, vnorm_scale, ← mulVec_mulVec, mul_left_comm R]
      exact mul_le_mul_of_nonneg_left ((ha i).apply _) (abs_nonneg _)
    _ ≤ R * vnorm v := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hR
      refine (le_abs_self _).trans ((dot_bound (fun i => |r i|) w).trans ?_)
      have ht : vnorm w = vnorm v := by
        apply (sq_eq_sq₀ (vnorm_nn _) (vnorm_nn _)).mp
        rw [vnorm_sq, dot_sq]
        exact pick_sum_sq H v
      rw [ht]
      refine mul_le_of_le_one_left (vnorm_nn _) ?_
      simpa only [vnorm_iff zero_le_one, dot_sq, sq_abs, one_pow] using hr


variable {p : ℕ} {S : ℝ}

def joinCoeff (r : I → ℝ) (A : ∀ i, Coeff p V (H i) Z) :
    Coeff p V (Σ i, H i) Z :=
  ∑ i, r i • (A i * ((1 : Mat (Word V p)) ⊗ₖ pick H i))

omit [Fintype Z] in
lemma atPower_join (r : I → ℝ) (A : ∀ i, Coeff p V (H i) Z) (v : V → ℝ) :
    atPower (joinCoeff r A) v = ∑ i, r i • (atPower (A i) v * pick H i) := by
  simp only [joinCoeff, atPower_sum, atPower_coef_smul, atPower_input]

omit [Fintype Z] in
lemma jet_at_join (r : I → ℝ) (A : ∀ i, Coeff p V (H i) Z) (u v : V → ℝ) (k : ℕ) (hk : k ≤ p) :
    atPower (jet (joinCoeff r A) u k) v =
      atPower (joinCoeff r (fun i => jet (A i) u k)) v := by
  refine jet_unique (g := fun k => atPower (joinCoeff r (fun i => jet (A i) u k)) v) ?_ hk
  intro t
  rw [atPower_join]
  simp only [atPower_join, atPower_line, Matrix.sum_mul, Matrix.smul_mul, Finset.smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => smul_comm _ _ _

lemma join_caps {A : ∀ i, Coeff p V (H i) Z} {u : V → ℝ}
    (hr : ∑ i, (r i)^2 ≤ 1) (hR : 0 ≤ R) (hs : 0 ≤ S)
    (ha : ∀ i, Caps (A i) u R S) : Caps (joinCoeff r A) u R S := by
  intro k hk
  have h : Op (joinCoeff r (fun i => jet (A i) u k)) (R*S^k) :=
    weighted_sum_op hr (by positivity) (fun i => ha i k hk)
  exact jet_bound (h.rep.congr fun v => (jet_at_join r A u v k hk).symm)

def rootWeights (w : I → ℝ) (L : ℝ) (i : I) := √(w i / L)

omit [Fintype I] in
lemma rootWeights_sq {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hl : 0 < L) (i : I) :
    rootWeights w L i ^ 2 = w i / L :=
  Real.sq_sqrt (div_nonneg (hw _) hl.le)

lemma rootWeights_sum {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hl : 0 < L) (h : ∑ i, w i ≤ L) :
    ∑ i, rootWeights w L i ^ 2 ≤ 1 := by
  simp only [rootWeights_sq hw hl, ← Finset.sum_div]
  exact (div_le_one hl).mpr h

/-- Aggregating a family of terms. The same low inputs are repeated at all positions. -/
def combine (A : ∀ i, Coeff p (U i) (H i) Z) (w : I → ℝ) (L N : ℝ) :
    Coeff p (Σ i, U i) (Σ i, H i) Z :=
  L • joinCoeff (rootWeights w L) (fun i => pre (A i) (N • pick U i))

lemma combine_caps {A : ∀ i, Coeff p (U i) (H i) Z} {v : ∀ i, U i → ℝ} {w : I → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hl : 0 < L) (h : ∑ i, w i ≤ L) (hn : 0 < N)
    (hR : 0 ≤ R) (hs : 0 ≤ S) (ha : ∀ i, Caps (A i) (v i) R S) :
    Caps (combine A w L N) (joinVec (fun _ => N⁻¹) v) (L*R) (S*N) := by
  apply Caps.scale _ hl.le
  refine join_caps (rootWeights_sum hw hl h) hR (mul_nonneg hs hn.le) ?_
  intro i
  apply Caps.pre
  · rw [pick_join_scaled _ _ hn]
    exact ha i
  · simpa only [mul_one] using (pick_op U i).scale hn.le

omit [Fintype Z] in
lemma combine_value {w : I → ℝ} (A : ∀ i, Coeff p (U i) (H i) Z)
    (v : ∀ i, U i → ℝ) (g : ∀ i, H i → ℝ) (hw : ∀ i, 0 ≤ w i) (hl : 0 < L) (hn : 0 < N) :
    atPower (combine A w L N) (joinVec (fun _ => N⁻¹) v) *ᵥ joinVec (rootWeights w L) g =
      ∑ i, w i • (atPower (A i) (v i) *ᵥ g i) := by
  rw [combine, atPower_coef_smul, atPower_join, smul_mulVec, sum_mulVec, Finset.smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_mulVec, ← mulVec_mulVec, pick_join, Matrix.mulVec_smul, atPower_pre,
    pick_join_scaled _ _ hn, smul_smul (rootWeights _ _ _), ← sq, rootWeights_sq hw hl,
    smul_smul, mul_div_cancel₀ _ hl.ne']

end LogRank.ScaleModel
