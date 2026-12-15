module

public import LogRank.GroupFourier.Features

/-!
# Analysis and synthesis in the unit-vector normalization

The norm of the Fourier vector is √d times the Hilbert–Schmidt norm
of the coefficient matrix. This is the weight used in the protocol.
-/
@[expose] public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate Matrix Classical
open Finset
namespace LogRank.GroupEntropy.Table

variable {G A : Type} [Group G] [Fintype G] [Fintype A] (P : Table G A)

def hat (a : A) : (G → ℂ) →ₗ[ℂ] P.Space a where
  toFun f := ((P.dim a : ℂ)^2 / (Fintype.card G : ℂ)) • ∑ g, f g • P.feat a g
  map_add' f h := by simp only [Pi.add_apply, add_smul, sum_add_distrib, smul_add]
  map_smul' c f := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_assoc]
    rw [← Finset.smul_sum, smul_comm]

def expand (a : A) : P.Space a →ₗ[ℂ] G → ℂ where
  toFun v g := ⟪P.feat a g, v⟫_ℂ
  map_add' x y := by ext g; simp [inner_add_right]
  map_smul' c x := by ext g; simp [inner_smul_right]

def component (a : A) : (G → ℂ) →ₗ[ℂ] G → ℂ := (P.expand a).comp (P.hat a)

def weight (f : G → ℂ) (a : A) : ℝ := ‖P.hat a f‖

def magnitude (f : G → ℂ) : ℝ := ∑ a, P.weight f a

def active (f : G → ℂ) : Finset A := univ.filter fun a => P.hat a f ≠ 0

@[simp] lemma mem_active (f : G → ℂ) (a : A) : a ∈ P.active f ↔ P.hat a f ≠ 0 := by
  simp [active]

lemma weight_nonneg (f : G → ℂ) (a : A) : 0 ≤ P.weight f a := norm_nonneg _

lemma weight_pos (f : G → ℂ) (a : A) : 0 < P.weight f a ↔ a ∈ P.active f := by
  rw [mem_active,weight,norm_pos_iff]

lemma hat_apply (a : A) (f : G → ℂ) :
    P.hat a f = ((P.dim a : ℂ)^2 / (Fintype.card G : ℂ)) • ∑ g, f g • P.feat a g := rfl

lemma expand_apply (a : A) (v : P.Space a) (g : G) :
    P.expand a v g = ⟪P.feat a g, v⟫_ℂ := rfl

lemma component_apply (a : A) (f : G → ℂ) : P.component a f = P.expand a (P.hat a f) := rfl

lemma hat_coord (a : A) (f : G → ℂ) (i : P.Coords a) :
    P.hat a f i = ((P.dim a : ℂ)^2 / Fintype.card G) * ∑ g, f g * P.feat a g i := by
  change EuclideanSpace.projₗ i (P.hat a f) = _
  simp only [hat_apply, map_smul, map_sum, smul_eq_mul]
  rfl

lemma expand_coord (a : A) (v : P.Space a) (g : G) :
    P.expand a v g = ∑ i, v i * conj (P.feat a g i) := by
  simp only [expand_apply, PiLp.inner_apply, RCLike.inner_apply]

lemma hat_expand (a : A) (v : P.Space a) : P.hat a (P.expand a v) = v := by
  ext i
  simp only [hat_coord, expand_coord, sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum, feat_orth, mul_ite, mul_zero]
  simp only [sum_ite_eq', mem_univ, ite_true]
  have hd := P.dim_ne a
  have hn : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

lemma hat_expand_ne {a b : A} (h : b ≠ a) (v : P.Space b) :
    P.hat a (P.expand b v) = 0 := by
  ext i
  simp only [hat_coord, expand_coord, sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum, P.feat_cross h, mul_zero, sum_const_zero]
  rw [mul_zero]
  rfl

lemma span_feat (a : A) : Submodule.span ℂ (Set.range (P.feat a)) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  rw [← P.hat_expand a v, hat_apply]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  exact fun g _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨g,rfl⟩)

lemma inner_hat (a : A) (f : G → ℂ) (v : P.Space a) :
    ⟪P.hat a f, v⟫_ℂ = ((P.dim a : ℂ)^2 / Fintype.card G) *
      ∑ g, conj (f g) * P.expand a v g := by
  simp only [hat_apply, inner_smul_left, sum_inner, expand_apply, map_div₀, map_pow, map_natCast]

lemma component_formula (a : A) (f : G → ℂ) (g : G) :
    P.component a f g = ((P.dim a : ℂ) / Fintype.card G) *
      ∑ t, f t * P.chi a (g * t⁻¹) := by
  rw [component_apply, expand_apply, hat_apply, inner_smul_right, inner_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [inner_smul_right, feat_inner, theta]
  have hd := P.dim_ne a
  have hn : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

theorem sum_component (f : G → ℂ) (g : G) : ∑ a, P.component a f g = f g := by
  have he (a : A) : P.component a f g =
      (∑ t, f t * (P.dim a * P.chi a (g * t⁻¹))) / Fintype.card G := by
    rw [component_formula, div_mul_eq_mul_div, mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [he]
  rw [← sum_div, sum_comm]
  simp_rw [← mul_sum]
  change (∑ t, f t * P.regular (g * t⁻¹)) / Fintype.card G = _
  simp [regular_eq, mul_inv_eq_one, Fintype.card_ne_zero]

end LogRank.GroupEntropy.Table
