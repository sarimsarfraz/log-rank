module
public import LogRank.GroupFourier.Mean

/-! Subtract the signed endpoint of the largest absolute conditional
mean in every block to obtain a bound on the remaining gap. -/
@[expose] public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate Matrix Classical
open Finset
namespace LogRank.GroupEntropy.Table

variable {G A : Type} [Group G] [Fintype G] [Fintype A] (P : Table G A)


open GroupBranch Bounded
variable (f : G → Bool)

def scalar (a : A) (g : G) := (P.component a (value f) g).re

lemma scalar_sum (g : G) : ∑ a ∈ P.active (value f), P.scalar f a g = sign (f g) := by
  have h := congrFun (P.decomposition (value f)) g
  rw [Finset.sum_apply] at h
  unfold scalar
  rw [← Complex.re_sum, h, value, Complex.ofReal_re]

lemma scalar_bound (a : A) (g : G) : |P.scalar f a g| ≤ P.weight (value f) a :=
  (Complex.abs_re_le_norm _).trans (P.component_le _ _ _)

lemma scalar_invariant (a : A) (g : G) (x : (P.rep a).ker) :
    P.scalar f a (g * x) = P.scalar f a g := by
  have he : P.feat a (g * x) = P.feat a g :=
    (P.feat_eq_iff a _ _).mpr (by rw [map_mul, ((P.rep a).mem_ker _).mp x.property, mul_one])
  simp only [scalar, component_apply, expand_apply, he]

lemma conditional_scalar (a : A) (z : ℝ) :
    ∑ g, (mean (GroupBranch.slice f (P.rep a).ker g) - z) * P.scalar f a g =
    ∑ g, (sign (f g) - z) * P.scalar f a g := by
  simp only [sub_mul, sum_sub_distrib, conditional_sum f _ _ (P.scalar_invariant f a)]

lemma endpoint_sum (H : Subgroup G) (M : ℝ)
    (hm : ∀ g, |mean (GroupBranch.slice f H g)| ≤ M) :
    ∑ g, |mean (GroupBranch.slice f H g) - sign (side f) * M| =
      (M - |mean f|) * Fintype.card G := by
  have he (g) : |mean (GroupBranch.slice f H g) - sign (side f) * M| =
      M - sign (side f) * mean (GroupBranch.slice f H g) := by
    have h := abs_le.mp (hm g)
    cases side f
    · simp only [sign, Bool.false_eq_true, ite_false, neg_mul, one_mul, sub_neg_eq_add]
      rw [abs_of_nonneg (by linarith)]
      ring
    simp only [sign, ite_true, one_mul]
    rw [abs_of_nonpos (by linarith)]
    ring
  simp only [he, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum,
    GroupBranch.slice_mean, ← mul_assoc, side_mean]
  ring

lemma endpoint_block (a : A) (M : ℝ)
    (hm : ∀ g, |mean (GroupBranch.slice f (P.rep a).ker g)| ≤ M) :
    (∑ g, (sign (f g) - sign (side f) * M) * P.scalar f a g) ≤
      (M - |mean f|) * Fintype.card G * P.weight (value f) a := by
  rw [← P.conditional_scalar, ← endpoint_sum f _ _ hm, sum_mul]
  refine sum_le_sum fun g _ => (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (P.scalar_bound f a g) (abs_nonneg _)

lemma endpoint_bound (M : ℝ) (hM : M ≤ 1)
    (hm : ∀ a ∈ P.active (value f), ∀ g, |mean (GroupBranch.slice f (P.rep a).ker g)| ≤ M) :
    gap f ≤ (M - |mean f|) * P.magnitude (value f) := by
  have h := sum_le_sum fun a ha => P.endpoint_block f a M (hm a ha)
  rw [sum_comm, ← mul_sum, ← P.magnitude_active] at h
  simp_rw [← mul_sum, P.scalar_sum, sub_mul, ← sq, sign_sq] at h
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum,
    GroupBranch.mean_sum] at h
  have he : sign (side f) * M * (mean f * Fintype.card G) =
      M * |mean f| * Fintype.card G := by rw [← side_mean]; ring
  rw [he] at h
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < Fintype.card G)
  unfold gap
  linarith only [h, mul_le_mul_of_nonneg_right (mul_le_of_le_one_left
    (abs_nonneg (mean f)) hM) (Nat.cast_nonneg (α := ℝ) (Fintype.card G))]

theorem bias_step {C : ℝ} (hl : P.magnitude (value f) ≤ C) :
    ∃ a ∈ P.active (value f), ∃ g : G,
      C * gap (GroupBranch.slice f (P.rep a).ker g) ≤ C * gap f - gap f := by
  have hn : (P.active (value f)).Nonempty := by
    by_contra! hh
    have h := P.magnitude_one f
    rw [P.magnitude_active, hh, sum_empty] at h
    norm_num at h
  let J := (P.active (value f)) ×ˢ (univ : Finset G)
  let Z (q : A × G) := |mean (GroupBranch.slice f (P.rep q.1).ker q.2)|
  obtain ⟨q,hq,hm⟩ := J.exists_max_image Z (hn.product univ_nonempty)
  have hb := P.endpoint_bound f (Z q) (mean_bound _)
    (fun a ha g => hm (a,g) (mem_product.mpr ⟨ha, mem_univ g⟩))
  have hp : 0 < P.magnitude (value f) := zero_lt_one.trans_le (P.magnitude_one f)
  have hnn : 0 ≤ Z q - |mean f| :=
    nonneg_of_mul_nonneg_left ((GroupBranch.gap_nn f).trans hb) hp
  have h := hb.trans (mul_le_mul_of_nonneg_left hl hnn)
  refine ⟨q.1,(mem_product.mp hq).1,q.2,?_⟩
  unfold gap at h ⊢
  unfold Z at h
  linarith only [h]

end LogRank.GroupEntropy.Table
