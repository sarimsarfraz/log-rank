module

public import LogRank.ScaleTransfer.Defect

/-! The adjoint witness and its exact value on the graph of the second input. -/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {H G I J X : Type} [Fintype H] [Fintype G] [Fintype J]
  {W : J → Type} [∀ j, Fintype (W j)] {N : Gauge (∀ i, W i)}
  {A : I → Matrix (∀ i, W i) H ℝ} {Y : Gauge G}
  {C : Matrix (∀ i, W i) (H × G) ℝ}
  {p : H → ℝ} {q d : G → ℝ} {F c M R r : ℝ}
  {w : ∀ i, W i → ℝ} {b ℓ g g' s t : ℕ}

/-- Scaled pullback of the product witness. -/
def target (C : Matrix (∀ i, W i) (H × G) ℝ) (w : ∀ i, W i → ℝ) (r : ℝ) :=
  r • (Cᵀ *ᵥ product w)

lemma target_dot (C : Matrix (∀ i, W i) (H × G) ℝ)
    (w : ∀ i, W i → ℝ) (r : ℝ) (x : H × G → ℝ) :
    x ⬝ᵥ target C w r = r * ((C *ᵥ x) ⬝ᵥ product w) := by
  rw [target,dotProduct_smul,smul_eq_mul,dotProduct_comm,← mv_dot,dotProduct_comm]

lemma target_bound (hR : 0 ≤ R) (hC : Bound C R) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hw : N.adm (product w)) : vnorm (target C w r) ≤ R := by
  apply real_dual_bound hR
  intro u hu
  rw [target_dot,abs_mul,abs_of_nonneg hr]
  exact (mul_le_of_le_one_left (abs_nonneg _) hr').trans
    ((dot_bound _ _).trans ((mul_le_of_le_one_right (vnorm_nn _) hw.1).trans
      ((hC _).trans (mul_le_of_le_one_right hR hu))))

def measured (C : Matrix (∀ i, W i) (H × G) ℝ)
    (O : Mat (Fin ℓ → ∀ i, W i)) (x : H → ℝ) (y : G → ℝ) :=
  O *ᵥ powR ℓ (C *ᵥ prodVec x y)

def Graph (p : H → ℝ) (q : G → ℝ) (Z : H × G → ℝ) (d : G → ℝ)
    (c : ℝ) (y : G → ℝ) : Prop :=
  y ⬝ᵥ d + y ⬝ᵥ q = c⁻¹ * (y ⬝ᵥ slice p Z)

variable {O : Mat (Fin ℓ → ∀ i, W i)}

lemma witness_value {u : (Fin ℓ → ∀ i, W i) → ℂ} (he : ∀ y, opC O (pw ℓ y) ⬝ᵥ u = (y ⬝ᵥ lift (product w))^ℓ)
    (x : H → ℝ) {y : G → ℝ} (hy : Graph p q (target C w r) d c y) :
    lift (measured C O x y) ⬝ᵥ (((c⁻¹*r:ℝ):ℂ)^ℓ • u) =
      (pair (lift x) (lift y) ⬝ᵥ lift (defect p (target C w r) d c) +
        pair (lift x) (lift y) ⬝ᵥ pair (lift p) (lift q))^ℓ := by
  rw [measured,← opC_lift,lift_pow,dotProduct_smul,smul_eq_mul,he,← mul_pow,
    ← lift_pair,← lift_pair,dot_lift,dot_lift,dot_lift,← Complex.ofReal_add,
    defect_graph hy,target_dot,← Complex.ofReal_mul,mul_assoc]

lemma witness_source (ho : ProductFilter N M ℓ O)
    (hw : N.adm (product w)) (hr : 0 ≤ r) (hr' : r ≤ 1) (hc : 1/3 ≤ c) :
    ∃ u, cnorm u ≤ 2*3^ℓ ∧ ∀ (x : H → ℝ) (y : G → ℝ),
      Graph p q (target C w r) d c y →
      lift (measured C O x y) ⬝ᵥ u =
        (pair (lift x) (lift y) ⬝ᵥ lift (defect p (target C w r) d c) +
          pair (lift x) (lift y) ⬝ᵥ pair (lift p) (lift q))^ℓ := by
  have hh := admC_lift hw
  rw [lift_product] at hh
  obtain ⟨u,hu,he⟩ := ho.pullback hh
  simp only [← lift_product] at he
  refine ⟨((c⁻¹*r:ℝ):ℂ)^ℓ • u,?_,fun x y hy => witness_value he x hy⟩
  rw [cnorm_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg hr,
    mul_comm]
  exact mul_le_mul hu (pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hr)
    ((mul_le_of_le_one_right (abs_nonneg _) hr').trans (inv_score hc).2) _)
    (pow_nonneg (mul_nonneg (abs_nonneg _) hr) _) (by norm_num)

end LogRank.ScaleTransfer.Coord
