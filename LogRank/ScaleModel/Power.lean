module
import Mathlib.Algebra.MvPolynomial.Funext
public import LogRank.ScaleModel.Trim
public import LogRank.ScaleAlgebra.Pad

/-! Pure powers and uniqueness of symmetric coefficients. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker


variable {U H Z V I : Type} [Fintype U] [Fintype H] [Fintype Z] [Fintype V]
  [Fintype I] {p q : ℕ}

abbrev Word (U : Type) (p : ℕ) := Fin p → U

def power (p : ℕ) (v : U → ℝ) : Word U p → ℝ :=
  pureTensor (fun _ => v)

omit [Fintype U] in
lemma power_apply (v : U → ℝ) (w : Word U p) : power p v w = ∏ i, v (w i) := rfl

omit [Fintype U] in
lemma power_smul (p : ℕ) (r : ℝ) (v : U → ℝ) :
    power p (r • v) = r^p • power p v := by
  ext w
  simp only [power_apply, Pi.smul_apply, smul_eq_mul, prod_mul_distrib, prod_const, card_univ,
    Fintype.card_fin]

lemma power_norm (p : ℕ) (v : U → ℝ) :
    vnorm (power p v) = vnorm v ^ p := by
  have h := product_norm (U := fun _ : Fin p => U) (fun _ => v)
  simp only [prod_const, card_univ, Fintype.card_fin] at h
  exact h

lemma power_fixed (p : ℕ) (v : U → ℝ) :
    symm U (Fin p) *ᵥ power p v = power p v := by
  apply symm_fixed
  intro x σ
  exact Equiv.prod_comp σ (fun i => v (x i))

omit [Fintype V] in
lemma power_map (p : ℕ) (A : Matrix V U ℝ) (v : U → ℝ) :
    tensorMap (fun _ : Fin p => A) *ᵥ power p v = power p (A *ᵥ v) :=
  tensorMap_apply _ _

/-- Minimal symmetric coefficient representing the polynomial on a pure tensor. -/
abbrev Coeff (p : ℕ) (U H Z : Type) := Matrix Z (Word U p × H) ℝ

def canonical (A : Coeff p U H Z) : Coeff p U H Z :=
  A * (symm U (Fin p) ⊗ₖ (1 : Mat H))

def atPower (A : Coeff p U H Z) (v : U → ℝ) : Matrix Z H ℝ :=
  slice A (power p v)


omit [Fintype Z] in
lemma canonical_power (A : Coeff p U H Z) (v : U → ℝ) :
    atPower (canonical A) v = atPower A v := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [atPower, canonical, atPower, slice_apply, slice_apply, ← mulVec_mulVec,
    kron_prodVec, power_fixed, one_mulVec]

omit [Fintype Z] in
lemma canonical_entry (A : Coeff p U H Z) (z : Z) (w : Word U p) (h : H) :
    canonical A z (w,h) = (symm U (Fin p) *ᵥ (fun x => A z (x,h))) w := by
  rw [canonical, Matrix.mul_apply, Fintype.sum_prod_type]
  simp [kroneckerMap_apply, Matrix.one_apply, mulVec_apply, dotProduct, mul_comm]
  exact sum_congr rfl fun i _ => congrArg (· * A z (i,h)) (congrFun (congrFun symm_tr w) i)

lemma Op.canonical {A : Coeff p U H Z} {R : ℝ} (h : Op A R) :
    Op (ScaleModel.canonical A) R :=
  h.on_right (by simpa only [mul_one] using
    (Op.of_small (symm_small (W := U) (A := Fin p))).kron (Op.one H))

private def multiplicity (w : Word U p) : U →₀ ℕ := ∑ i, Finsupp.single (w i) 1

omit [Fintype U] in
private lemma mult_eval (w : Word U p) (v : U → ℝ) :
    (multiplicity w).prod (fun j n => v j ^ n) = power p v w := by
  rw [power_apply, multiplicity]
  induction (univ : Finset (Fin p)) using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi, Finsupp.prod_add_index
      (fun _ _ => pow_zero _) (fun _ _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun j (n : ℕ) => v j ^ n) (pow_zero _), pow_one, ih]

omit [Fintype U] in
private lemma mult_count (w : Word U p) (f : U → ℕ) :
    (multiplicity w).sum (fun j n => f j * n) = ∑ i, f (w i) := by
  rw [multiplicity]
  induction (univ : Finset (Fin p)) using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, Finsupp.sum_add_index
      (fun _ _ => mul_zero _) (fun _ _ _ _ => mul_add _ _ _),
      Finsupp.sum_single_index (mul_zero _), mul_one, ih]

omit [Fintype U] in
private lemma mult_perm {w z : Word U p} (h : multiplicity w = multiplicity z) :
    ∃ σ : Equiv.Perm (Fin p), w ∘ σ = z := by
  apply perm_of_count
  intro f
  rw [← mult_count, ← mult_count, h]


private def asPolynomial (a : Word U p → ℝ) : MvPolynomial U ℝ :=
  ∑ w, MvPolynomial.monomial (multiplicity w) (a w)

private lemma asPolynomial_eval (a : Word U p → ℝ) (v : U → ℝ) :
    MvPolynomial.eval v (asPolynomial a) = a ⬝ᵥ power p v := by
  simp only [asPolynomial, map_sum, MvPolynomial.eval_monomial, mult_eval, dotProduct]

private lemma asPolynomial_coeff {a : Word U p → ℝ}
    (h : ∀ w (σ : Equiv.Perm (Fin p)), a (w ∘ σ) = a w) (w : Word U p) :
    (asPolynomial a).coeff (multiplicity w) =
      ((univ.filter (fun z : Word U p => multiplicity z = multiplicity w)).card : ℝ) * a w := by
  simp only [asPolynomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [← sum_filter, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun z hz => ?_
  obtain ⟨σ, hσ⟩ := mult_perm (mem_filter.mp hz).2
  rw [← hσ, h]

/-- A symmetric tensor is determined by its values on pure powers. -/
lemma power_ext {a b : Word U p → ℝ}
    (ha : ∀ w (σ : Equiv.Perm (Fin p)), a (w ∘ σ) = a w)
    (hb : ∀ w (σ : Equiv.Perm (Fin p)), b (w ∘ σ) = b w)
    (h : ∀ v, a ⬝ᵥ power p v = b ⬝ᵥ power p v) : a = b := by
  have he : asPolynomial a = asPolynomial b := by
    apply MvPolynomial.funext
    intro v
    rw [asPolynomial_eval, asPolynomial_eval, h]
  funext w
  have hw := congrArg (fun Q : MvPolynomial U ℝ => Q.coeff (multiplicity w)) he
  rw [asPolynomial_coeff ha, asPolynomial_coeff hb] at hw
  apply mul_left_cancel₀ _ hw
  have hpos : 0 < (univ.filter (fun z : Word U p => multiplicity z = multiplicity w)).card :=
    card_pos.mpr ⟨w, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  positivity

omit [Fintype Z] in
lemma canonical_ext {A B : Coeff p U H Z} (h : ∀ v, atPower A v = atPower B v) :
    canonical A = canonical B := by
  ext z ⟨w,j⟩
  rw [canonical_entry, canonical_entry]
  refine congrFun (power_ext (symm_invariant _) (symm_invariant _) ?_) w
  intro v
  have hv := congrArg (fun M : Matrix Z H ℝ => M z j) (h v)
  rw [atPower, atPower, slice_entry, slice_entry] at hv
  rwa [dotProduct_comm, mv_dot, symm_tr, power_fixed, dotProduct_comm, dotProduct_comm
    (symm _ _ *ᵥ _), mv_dot, symm_tr, power_fixed, dotProduct_comm (power _ _)]

end LogRank.ScaleModel

