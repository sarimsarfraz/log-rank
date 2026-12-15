module
public import LogRank.ScaleModel.Caps

/-! Factorization of means under a directional second-moment bound. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker


variable {X U V H Z : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype H] [Fintype Z]
  {μ : Law X} {u : X → U → ℝ} {v : X → V → ℝ} {a b : ℝ}

lemma E_square (μ : Law X) (f : X → ℝ) : (μ.E f)^2 ≤ μ.E (fun x => (f x)^2) := by
  have h := μ.E_nonneg fun x => sq_nonneg (μ.E f - f x)
  simp only [sub_sq, Law.E_add, Law.E_sub, Law.E_mul_left, Law.E_const] at h
  linarith only [h]

lemma Bdd.mean (h : Bdd μ u a) : vnorm (Gram.mean μ u) ≤ a :=
  (vnorm_mean μ u).trans (μ.E_le_of_forall_le h)

lemma Op.average {A : X → Matrix Z H ℝ} (ha : 0 ≤ a)
    (h : ∀ x, 0 < μ x → Op (A x) a) : Op (∑ x, μ x • A x) a := by
  refine ⟨ha, fun v => ?_⟩
  rw [sum_mulVec]
  simp only [smul_mulVec]
  exact (vnorm_mean μ (fun x => A x *ᵥ v)).trans (μ.E_le_of_forall_le fun x hx => (h x hx).apply v)

lemma Spread.mean (h : Spread μ u (a^2)) (ha : 0 ≤ a) :
    vnorm (Gram.mean μ u) ≤ a := by
  let y := Gram.mean μ u
  have hy : μ.E (fun x => u x ⬝ᵥ y) = y ⬝ᵥ y := by
    conv_rhs => lhs; unfold y
    simp only [Gram.mean, sum_dotProduct, smul_dotProduct, smul_eq_mul, Law.E, y]
  have he := (E_square μ (fun x => u x ⬝ᵥ y)).trans (h y)
  rw [hy] at he
  rw [vnorm_iff ha]
  exact le_of_not_gt fun hc => by
    have hp := (sq_nonneg a).trans_lt hc
    exact (not_lt_of_ge he) (by rw [sq (y ⬝ᵥ y)]; exact mul_lt_mul_of_pos_right hc hp)

lemma Spread.mean_product (h : Spread μ u (a^2)) (ha : 0 ≤ a)
    (hB : Bdd μ v b) (hb : 0 ≤ b) :
    vnorm (Gram.mean μ (fun x => prodVec (u x) (v x))) ≤ a*b := by
  let A := moment μ v u
  have hid : asMat (Gram.mean μ (fun x => prodVec (u x) (v x))) = Aᵀ := by
    ext i j
    simp only [asMat, of_apply, A, moment, Gram.mean, transpose_apply, Finset.sum_apply,
      Matrix.sum_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, vecMulVec_apply, prodVec,
      mul_comm]
  have hsq : hs2 A = μ.E (fun x => v x ⬝ᵥ (A *ᵥ u x)) := by
    rw [hs2_tr, trace_mul_comm]
    simpa only [transpose_transpose] using moment_test μ v u Aᵀ
  have hdom : μ.E (fun x => (v x ⬝ᵥ (A *ᵥ u x))^2) ≤
      b^2 * μ.E (fun x => vnorm (A *ᵥ u x)^2) := by
    rw [← Law.E_mul_left]
    refine μ.E_mono fun x hx => ?_
    rw [vnorm_sq]
    exact (dot_cs _ _).trans (mul_le_mul_of_nonneg_right
      ((vnorm_iff hb).mp (hB x hx)) (dot_nn _))
  have hcost := (E_square μ (fun x => v x ⬝ᵥ (A *ᵥ u x))).trans
    (hdom.trans (mul_le_mul_of_nonneg_left (h.image A) (sq_nonneg _)))
  rw [← hsq, sq (hs2 A), ← mul_assoc, mul_comm (b^2), ← mul_pow] at hcost
  rw [vnorm_iff (mul_nonneg ha hb), ← asMat_cost, hid, hs2_transpose]
  exact le_of_not_gt fun hc => (not_lt_of_ge hcost)
    (mul_lt_mul_of_pos_right hc ((sq_nonneg _).trans_lt hc))

omit [Fintype U] [Fintype V] in
lemma centered_product (μ : Law X) (u : X → U → ℝ) (v : X → V → ℝ) :
    Gram.mean μ (fun x => prodVec (u x) (v x)) -
      prodVec (Gram.mean μ u) (Gram.mean μ v) =
        Gram.mean μ (fun x => prodVec (u x - Gram.mean μ u) (v x)) := by
  ext i
  simp only [Gram.mean, prodVec, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  simp only [mul_sub, sub_mul, sum_sub_distrib]
  congr 1
  rw [Finset.mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

omit [Fintype V] in
lemma mean_matrix (μ : Law X) (A : Matrix V U ℝ) (u : X → U → ℝ) :
    Gram.mean μ (fun x => A *ᵥ u x) = A *ᵥ Gram.mean μ u := by
  simp only [Gram.mean, mulVec_sum, Matrix.mulVec_smul]

lemma power_succ (p : ℕ) (u : U → ℝ) :
    power (p+1) u = push (Fin.consEquiv (fun _ : Fin (p+1) => U)) *ᵥ prodVec u (power p u) := by
  funext x
  rw [push_apply, power_apply, Fin.prod_univ_succ]
  rfl


lemma vnorm_triangle (x y z : U → ℝ) :
    vnorm (x-z) ≤ vnorm (x-y) + vnorm (y-z) := by
  simpa only [sub_add_sub_cancel] using vnorm_add (x-y) (y-z)

lemma vnorm_prod_change (u : U → ℝ) (v w : V → ℝ) :
    vnorm (prodVec u v - prodVec u w) = vnorm u * vnorm (v-w) := by
  rw [← vnorm_prod]
  congr 1
  funext i
  simp [prodVec, mul_sub]

lemma Bdd.power (h : Bdd μ u 1) (p : ℕ) :
    Bdd μ (fun x => ScaleModel.power p (u x)) 1 := by
  intro x hx
  rw [power_norm]
  exact pow_le_one₀ (vnorm_nn _) (h x hx)

lemma mean_power_error (hu : Bdd μ u 1)
    (h : Spread μ (fun x => u x - mean μ u) (a^2)) (ha : 0 ≤ a) (p : ℕ) :
    vnorm (mean μ (fun x => power p (u x)) - power p (mean μ u)) ≤ p*a := by
  induction p with
  | zero =>
    have hh : mean μ (fun x => power 0 (u x)) = power 0 (mean μ u) := by
      funext w
      simp [mean, Finset.sum_apply, power_apply, μ.total]
    simp [hh]
  | succ p ih =>
    simp only [power_succ, mean_matrix, ← Matrix.mulVec_sub]
    refine (vnorm_small (push_small (Fin.consEquiv _).injective) _).trans ?_
    refine (vnorm_triangle _ (prodVec (mean μ u) (mean μ (fun x => power p (u x)))) _).trans ?_
    rw [centered_product, vnorm_prod_change]
    have hh := h.mean_product ha (hu.power p) zero_le_one
    have hq := (mul_le_of_le_one_left (vnorm_nn _) hu.mean).trans ih
    push_cast
    linarith only [hh,hq]

omit [Fintype Z] in
lemma slice_mean (μ : Law X) (A : Matrix Z (U × H) ℝ) (u : X → U → ℝ) :
    slice A (mean μ u) = ∑ x, μ x • slice A (u x) := by
  simp only [mean, slice_sum, slice_smul]

omit [Fintype Z] in
lemma slice_sub (A : Matrix Z (U × H) ℝ) (u v : U → ℝ) :
    slice A (u-v) = slice A u - slice A v := by
  ext i j
  rw [Matrix.sub_apply, slice_entry, slice_entry, slice_entry, dotProduct_sub]

lemma Op.shift_center {A : Coeff p U H Z} (hA : Op A b)
    (hu : Bdd μ u 1) (h : Spread μ (fun x => u x - Gram.mean μ u) (a^2)) (ha : 0 ≤ a) :
    Op ((∑ x, μ x • ScaleModel.atPower A (u x)) - ScaleModel.atPower A (Gram.mean μ u))
      (b*(p*a)) := by
  simp only [ScaleModel.atPower, ← slice_mean, ← slice_sub]
  exact (hA.slice _).mono (mul_le_mul_of_nonneg_left (mean_power_error hu h ha p) hA.nn)

end LogRank.ScaleModel
