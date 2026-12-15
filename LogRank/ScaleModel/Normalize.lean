module
public import LogRank.ScaleModel.Operator

/-! Normalization of a label-dependent coefficient and its exact centered correction. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker ComplexOrder

variable {X U H Z : Type} [Fintype X] [Fintype U] [Fintype H] [Fintype Z]
  {P M B : ℝ} {μ : Law X}

/-- Matrix pencil evaluated in its first variable. -/
def slice (A : Matrix Z (U × H) ℝ) (u : U → ℝ) : Matrix Z H ℝ :=
  A * inject u 1

omit [Fintype Z] in
lemma slice_apply (A : Matrix Z (U × H) ℝ) (u : U → ℝ) (v : H → ℝ) :
    slice A u *ᵥ v = A *ᵥ prodVec u v := by
  rw [slice, ← mulVec_mulVec]
  congr 1
  ext i
  simp [mulVec_apply, dotProduct, inject, Matrix.one_apply, prodVec]

lemma Op.slice {A : Matrix Z (U × H) ℝ} (ha : Op A P) (u : U → ℝ) :
    Op (ScaleModel.slice A u) (P*vnorm u) :=
  ha.comp (Op.inject u H)

omit [Fintype Z] in
lemma slice_comp {W : Type} [Fintype W] (A : Matrix Z (U × H) ℝ)
    (B : Matrix H W ℝ) (u : U → ℝ) :
    slice (A * ((1 : Mat U) ⊗ₖ B)) u = slice A u * B := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [slice_apply, ← mulVec_mulVec, kron_prodVec, one_mulVec, ← mulVec_mulVec, slice_apply]

/-- The averaged weighted matrix in a paired test. -/
def averagePair (μ : Law X) (L A : X → Matrix Z H ℝ) : Mat H :=
  ∑ x, μ x • ((L x)ᵀ * A x)

lemma averagePair_test (μ : Law X) (L A : X → Matrix Z H ℝ) (v w : H → ℝ) :
    v ⬝ᵥ (averagePair μ L A *ᵥ w) =
      μ.E (fun x => (L x *ᵥ v) ⬝ᵥ (A x *ᵥ w)) := by
  simp only [averagePair, sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul,
    smul_eq_mul, ← mulVec_mulVec, mv_dot ((L _)ᵀ), transpose_transpose, Law.E]

lemma averagePair_gram (μ : Law X) (A : X → Matrix Z H ℝ) (v : H → ℝ) :
    quad (averagePair μ A A) v = μ.E (fun x => vnorm (A x *ᵥ v)^2) := by
  simp only [quad, averagePair_test, vnorm_sq]

omit [Fintype H] in
lemma averagePair_psd (μ : Law X) (A : X → Matrix Z H ℝ) :
    (averagePair μ A A).PosSemidef :=
  posSemidef_sum _ fun x _ => (gram_psd (A x)).smul (μ.nn x)

/-- The two inverse normalizers of the high field. -/
structure Normalization (μ : Law X) (A : X → Matrix Z H ℝ) where
  D : Mat H
  E : Mat H
  Dsym : Dᵀ = D
  Esym : Eᵀ = E
  DE : D * E = 1
  ED : E * D = 1
  sq : D * D = 1 + averagePair μ A A

namespace Normalization
variable {A : X → Matrix Z H ℝ} (N : Normalization μ A)

def make (μ : Law X) (A : X → Matrix Z H ℝ) : Normalization μ A :=
  let h := PosDef.one.add_posSemidef (averagePair_psd μ A)
  ⟨_, _, root_symm _, inv_symm (root_pd h), right_inv (root_pd h),
    left_inv (root_pd h), root_mul _⟩

def L (x : X) := A x * N.E

lemma gram : N.Eᵀ * (1 + averagePair μ A A) * N.E = 1 := by
  rw [← N.sq, N.Esym, ← Matrix.mul_assoc N.E N.D, N.ED, Matrix.one_mul, N.DE]

lemma contract : Op N.E 1 := by
  apply Op.of_small
  intro v
  have h := congrArg (fun T => quad T v) N.gram
  rw [quad_compress, quad_plus, quad_one, quad_one] at h
  exact (le_add_of_nonneg_right (quad_nonneg (averagePair_psd _ _) _)).trans h.le

lemma mean_normalized (v : H → ℝ) :
    μ.E (fun x => vnorm (N.L x *ᵥ v)^2) ≤ v ⬝ᵥ v := by
  simp only [L, ← mulVec_mulVec, ← averagePair_gram]
  have h := congrArg (fun T => quad T v) N.gram
  rw [quad_compress, quad_plus, quad_one, quad_one] at h
  exact (le_add_of_nonneg_left (dot_nn _)).trans h.le


lemma average : averagePair μ N.L A = N.D - N.E := by
  have h : averagePair μ N.L A = N.E * averagePair μ A A := by
    simp only [averagePair, L, transpose_mul, N.Esym, Matrix.mul_sum,
      Matrix.mul_smul, Matrix.mul_assoc]
  have he : N.E * (1 + averagePair μ A A) = N.D := by
    rw [← N.sq, ← Matrix.mul_assoc, N.ED, Matrix.one_mul]
  rw [Matrix.mul_add, Matrix.mul_one] at he
  rw [h, ← he, add_sub_cancel_left]

lemma average_bound (hP : 0 ≤ P) (hA : ∀ x, 0 < μ x → Op (A x) P) :
    Op (averagePair μ N.L A) P := by
  rw [N.average]
  refine ⟨hP, fun v => ?_⟩
  rw [vnorm_iff (mul_nonneg hP (vnorm_nn _)), mul_pow, vnorm_sq, sub_mulVec, dot_sub_sq]
  have hD : (N.D *ᵥ v) ⬝ᵥ (N.D *ᵥ v) = v ⬝ᵥ v + quad (averagePair μ A A) v := by
    rw [← quad_gram, N.Dsym, N.sq, quad_plus, quad_one]
  have hp : quad (averagePair μ A A) v ≤ P^2 * (v ⬝ᵥ v) := by
    rw [averagePair_gram]
    refine μ.E_le_of_forall_le fun x hx => ?_
    rw [vnorm_sq]
    exact (hA x hx).quad v
  rw [hD, mv_dot N.E (N.D *ᵥ v) v, N.Esym,
    mulVec_mulVec, N.ED, one_mulVec]
  linarith only [hp, N.contract.small v]

/-- The bounded field remaining after the centered correction is removed. -/
def active (h : X → H → ℝ) (x : X) :=
  (N.L x)ᵀ *ᵥ (A x *ᵥ h x) + N.E *ᵥ h x

def correction (h : X → H → ℝ) (x : X) :=
  (averagePair μ N.L A - (N.L x)ᵀ * A x) *ᵥ h x

lemma exact_split (h : X → H → ℝ) (x : X) :
    A x *ᵥ h x = N.L x *ᵥ (N.active h x + N.correction h x) := by
  have he : N.active h x + N.correction h x = N.D *ᵥ h x := by
    rw [active, correction, N.average, sub_mulVec, sub_mulVec, ← mulVec_mulVec]
    abel
  rw [he, L, mulVec_mulVec, Matrix.mul_assoc, N.ED, Matrix.mul_one]

lemma active_bound {ν : Law X} {h : X → H → ℝ} (hh : Bdd ν h 1)
    (hF : Bdd ν (fun x => A x *ᵥ h x) B) (hL : ∀ x, 0 < ν x → Op (N.L x) M) :
    Bdd ν (N.active h) (M*B + 1) := by
  intro x hx
  refine (vnorm_add _ _).trans (add_le_add ((hL x hx).transpose.eval (hF x hx)) ?_)
  simpa only [one_mul] using N.contract.eval (hh x hx)

lemma correction_bound {ν : Law X} {h : X → H → ℝ} {c : ℝ} (hh : Bdd ν h 1)
    (hP : 0 ≤ P) (hA : ∀ x, 0 < μ x → Op (A x) P)
    (hL : ∀ x, 0 < ν x → Op (N.L x) M) (g : Shift μ ν c) :
    Bdd ν (N.correction h) (P+M*P) := by
  intro x hx
  have hp := (N.average_bound hP hA).sub
    ((hL x hx).transpose.comp (hA x (g.support hx)))
  simpa only [mul_one, correction] using hp.eval (hh x hx)


open ScaleCuts ScaleTransfer

/-- One restriction after normalizing an arbitrary pencil controls its slices,
uniformly over the full last space. -/
theorem pencil {C D K R a : ℝ} {L : ℕ} (hop : ScaleCuts.Operator C L)
    (hK : 2 ≤ K) (hD : 1 ≤ D) (hR : 4 ≤ R) (ha : 0 < a) (ha' : a ≤ 1)
    (hlarge : (2+D+1/a+log (2*R))^L ≤ log K)
    (hU : (Fintype.card U : ℝ) ≤ K^D) (hH : (Fintype.card H : ℝ) ≤ K^D)
    (hZ : (Fintype.card Z : ℝ) ≤ K^D)
    {F : Matrix Z (U × H) ℝ} (hF : Op F R) {u : X → U → ℝ}
    (hu : Bdd μ u 1) (hs : Scalar μ K a u)
    (N : Normalization μ (fun x => slice F (u x))) :
    ∃ ν : Law X, Shift μ ν (log 2) ∧
      ∀ x, 0 < ν x → Op (N.L x) (2*multiplier C D a) := by
  let G := F * ((1 : Mat U) ⊗ₖ N.E)
  have hg : Op G R := hF.on_right (by
    simpa only [one_mul] using (Op.one U).kron N.contract)
  have he (x : X) (v : H → ℝ) :
      G *ᵥ prodVec (u x) v = N.L x *ᵥ v := by
    rw [← slice_apply, show G = F * _ from rfl, slice_comp]; rfl
  have hp := hop hK hD hR ha ha' zero_lt_one le_rfl (by simpa only [div_one] using hlarge)
    hU hH hZ μ u G hg.bound hu hs
  have ht : exp (-(K^(a/2))) ≤ (2:ℝ)⁻¹ := by
    have hpow : 1 ≤ K^(a/2) :=
      one_le_rpow (by linarith only [hK]) (by positivity)
    rw [exp_neg]
    exact inv_anti₀ (by norm_num) (by linarith only [add_one_le_exp (K^(a/2)),hpow])
  generalize hbad : (fun x => ∃ v : H → ℝ, _) = E at hp
  have hm : (2:ℝ)⁻¹ ≤ μ.prob (fun x => ¬ E x) := by
    rw [Stretched.prob_not]
    linarith only [ht,hp]
  obtain ⟨ν, hn, hgood⟩ := Shift.on_weight (by norm_num) hm
  refine ⟨ν, hn, fun x hx => ⟨by unfold multiplier; positivity, fun v => ?_⟩⟩
  have h := hgood x hx
  rw [← hbad] at h
  push Not at h
  specialize h v
  simp only [he, one_pow, one_mul] at h
  rw [vnorm_iff (mul_nonneg (by unfold multiplier; positivity) (vnorm_nn _)),
    mul_pow, mul_pow, vnorm_sq, ← vnorm_sq]
  have hn' := mul_le_mul_of_nonneg_left (N.mean_normalized v)
    (sq_nonneg (multiplier C D a))
  linarith only [h, hn', mul_nonneg (sq_nonneg (multiplier C D a)) (dot_nn v)]

end Normalization
end LogRank.ScaleModel
