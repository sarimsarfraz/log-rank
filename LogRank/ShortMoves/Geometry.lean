module
public import LogRank.ShortMoves.Alphabet
public import LogRank.ShortMoves.Covers

/-! Rank and Euclidean factorization of the mixed difference. -/
@[expose] public section
noncomputable section
namespace LogRank.ShortMoves
open Finset
open scoped Classical Pointwise


open Matrix Real

variable {P Q X Y ι : Type} [Fintype ι] {I : X → Type} {J : Y → Type}
  (f : P → Q → Bool) (a : X → P) (b : Y → Q)
  (m : ∀ x, I x → P) (n : ∀ y, J y → Q)

theorem difference_rank [Fintype P] [Fintype Q] [Fintype Y] [∀ y, Fintype (J y)] :
    (Matrix.of (difference f a b m n)).rank ≤
      (Matrix.of fun p q => LogRank.sign (f p q)).rank := by
  apply TwoThirds.Factors.rank_le
  obtain ⟨K,_,hk,s,t,he⟩ := TwoThirds.Factors.full fun p q => LogRank.sign (f p q)
  refine ⟨K,inferInstance,hk,fun k i => (s k (a i.1) - s k (m i.1 i.2))/2,
    fun k j => t k (b j.1) - t k (n j.1 j.2),?_⟩
  intro i j
  simp only [difference,he,← sum_sub_distrib,← sum_add_distrib,Finset.sum_div]
  exact sum_congr rfl fun k _ => by ring

theorem center_rank [Fintype Q] [Fintype Y] :
    (Matrix.of fun x y => LogRank.sign (f (a x) (b y))).rank ≤
      (Matrix.of fun p q => LogRank.sign (f p q)).rank :=
  Matrix.rank_submatrix_le (Matrix.of fun p q => LogRank.sign (f p q)) a b

def side (s : P → ι → ℝ) (a : X → P) (m : ∀ x, I x → P) (c : ℝ) (i : Σ x, I x) :=
  c • (s (a i.1) - s (m i.1 i.2))

lemma side_bound {D A : ℝ} (s : P → ι → ℝ)
    (hs : ∀ x i, (s (a x) - s (m x i)) ⬝ᵥ (s (a x) - s (m x i)) ≤ 4*A^2)
    {c : ℝ} (hc : c^2*A^2 ≤ D) (i : Σ x, I x) :
    side s a m c i ⬝ᵥ side s a m c i ≤ 1+4*D := by
  rw [side,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq]
  exact (mul_le_mul_of_nonneg_left (hs i.1 i.2) (sq_nonneg _)).trans (by linarith)

theorem factor (s : P → ι → ℝ) (t : Q → ι → ℝ) {L A B : ℝ}
    (hl : 0 < L) (ha : 0 < A) (hb : 0 < B)
    (he : ∀ p q, LogRank.sign (f p q) = L * (s p ⬝ᵥ t q))
    (hs : ∀ x i, (s (a x) - s (m x i)) ⬝ᵥ (s (a x) - s (m x i)) ≤ 4*A^2)
    (ht : ∀ y j, (t (b y) - t (n y j)) ⬝ᵥ (t (b y) - t (n y j)) ≤ 4*B^2) :
    ∃ (u : (Σ x, I x) → ι → ℝ) (v : (Σ y, J y) → ι → ℝ),
      (∀ x, u x ⬝ᵥ u x ≤ 1+4*L*A*B) ∧ (∀ y, v y ⬝ᵥ v y ≤ 1+4*L*A*B) ∧
        ∀ x y, difference f a b m n x y = u x ⬝ᵥ v y := by
  have hd : 0 < L*A*B := by positivity
  let D := L*A*B
  have hd' : 0 ≤ D := hd.le
  let c := √D / A
  let d := √D / (2*B)
  have hc : c^2*A^2 ≤ D := by
    unfold c
    rw [div_pow,Real.sq_sqrt hd',div_mul_cancel₀ _ (by positivity)]
  have hd₁ : d^2*B^2 ≤ D := by
    unfold d
    rw [div_pow,Real.sq_sqrt hd']
    field_simp
    linarith
  have hcd : c*d = L/2 := by
    unfold c d
    rw [div_mul_div_comm,← sq,Real.sq_sqrt hd']
    unfold D
    field_simp
  rw [show 1+4*L*A*B = 1+4*D by unfold D; ring]
  refine ⟨side s a m c,side t b n d,side_bound a m s hs hc,
    side_bound b n t ht hd₁,?_⟩
  intro i j
  simp only [difference,he,side,smul_dotProduct,dotProduct_smul,smul_eq_mul,sub_dotProduct,
    dotProduct_sub]
  rw [← mul_sub c,← mul_assoc d c,mul_comm d c,hcd]
  ring

end LogRank.ShortMoves
