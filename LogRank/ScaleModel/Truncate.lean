module
public import LogRank.ScaleModel.Homogeneous

/-! Compressing a single coefficient when the discarded derivatives have small operator norm. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker


variable {U H Z : Type} [Fintype U] [Fintype H] [Fintype Z]
  {p q m i j : ℕ} {R D P S ε : ℝ} {A : Coeff p U H Z} {x y : U → ℝ}

/-- The omitted terms after freeing at most q - m positions. -/
def TailSmall (A : Coeff p U H Z) (q m : ℕ) (y x : U → ℝ) (ε : ℝ) : Prop :=
  ∀ i, q < i → i ≤ p → ∀ j, j+m ≤ q → Op (jet (jet A y i) (x-y) j) ε

/-- Expansion from one center through degree q. -/
def cut (A : Coeff p U H Z) (q : ℕ) (y x : U → ℝ) : Matrix Z H ℝ :=
  homogenize q (jet A y) 1 (x-y)

omit [Fintype Z] in
lemma cut_exact (A : Coeff p U H Z) (x y : U → ℝ) :
    cut A p y x = atPower A x := by
  rw [cut, homogenize_at, ← atPower_taylor, add_sub_cancel]

lemma TailSmall.error (h : TailSmall A q m y x ε) (he : 0 ≤ ε) (hq : q ≤ p)
    (hj : j+m ≤ q) :
    Op (jet A x j - translate q (jet A y) (x-y) j) ((p+1:ℝ)*ε) := by
  have hq' : range (q+1) ⊆ range (p+1) := range_mono (by omega)
  rw [jet_translate A x y (show j ≤ p by omega), translate, ← sum_sdiff_eq_sub hq']
  have ht (i : ℕ) (hi : i ∈ range (p+1) \ range (q+1)) :
      Op (jet (jet A y i) (x-y) j) ε := by
    simp only [mem_sdiff, mem_range] at hi
    exact h i (by omega) (by omega) j hj
  apply (Op.sum_bound ht).mono
  apply mul_le_mul_of_nonneg_right _ he
  simpa using (show ((range (p+1) \ range (q+1)).card:ℝ) ≤ (range (p+1)).card by
    exact_mod_cast card_le_card sdiff_subset)

lemma TailSmall.value (h : TailSmall A q m y x ε) (he : 0 ≤ ε) (hq : q ≤ p)
    (hm : m ≤ q) :
    Op (atPower A x - cut A q y x) ((p+1:ℝ)*ε) := by
  have hh := (h.error he hq (show 0+m ≤ q by omega)).atPower x
  have heq (B C : Coeff 0 U H Z) : atPower (B-C) x = atPower B x - atPower C x := by
    simp only [atPower, slice, Matrix.sub_mul]
  simpa only [heq, jet_zero, translate, atPower_sum, cut, homogenize_at, pow_zero, mul_one] using hh

lemma high_jet_bound {B : Coeff i U H Z} (h : Op B R)
    (hx : vnorm x ≤ 1) (hy : vnorm y ≤ 1) (hi : i ≤ q) (j : ℕ) :
    Op (jet B (x-y) j) (4^q * R) := by
  have hr := h.nn
  by_cases hj : j ≤ i
  · apply (h.jet _ hj).mono
    have ht : vnorm (x-y) ≤ 2 :=
      (vnorm_sub _ _).trans (by linarith only [hx,hy])
    have h1 := (choose_bound i j).trans (pow_le_pow_right₀ (by norm_num) hi)
    have h2 := (pow_le_pow_left₀ (vnorm_nn _) ht (i-j)).trans
      (pow_le_pow_right₀ (by norm_num) ((Nat.sub_le i j).trans hi))
    have hn := vnorm_nn (x-y)
    calc
      _ ≤ 2^q * (R * 2^q) := by gcongr
      _ = _ := by rw [mul_left_comm, ← mul_pow]; norm_num; ring
  · rw [jet_large _ _ (lt_of_not_ge hj)]
    exact (Op.zero _ _).mono (by positivity)

lemma high_translate_bound (h : Caps A y (2*P) S)
    (hx : vnorm x ≤ 1) (hy : vnorm y ≤ 1) (hq : q ≤ p)
    (hs : 1 ≤ S) (hD : S^q ≤ D^j) :
    Op (translate q (jet A y) (x-y) j) (((q+1:ℝ)*4^q*2*P)*D^j) := by
  have ht (i : ℕ) (hi : i ∈ range (q+1)) :
      Op (jet (jet A y i) (x-y) j) (4^q * (2*P*D^j)) := by
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    have hh := (pow_le_pow_right₀ hs hi').trans hD
    exact high_jet_bound ((h i (hi'.trans hq)).mono
      (mul_le_mul_of_nonneg_left hh h.nn)) hx hy hi' j
  simpa only [translate, card_range, Nat.cast_add, Nat.cast_one, mul_assoc] using Op.sum_bound ht

def truncationFactor (q : ℕ) : ℝ := ((q:ℝ)+1)^2 * (2^q * ((q+1:ℝ)*4^q*2))

lemma truncationFactor_one (q : ℕ) : 1 ≤ truncationFactor q := by
  unfold truncationFactor
  have h : 1 ≤ (q:ℝ)+1 := by simp
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h
        (one_le_pow₀ (by norm_num))) (by norm_num)))


lemma translate_bound (h : TailSmall A q m y x ε) (ha : Caps A x P S)
    (hb : Caps A y (2*P) S) (hx : vnorm x ≤ 1) (hy : vnorm y ≤ 1)
    (hq : q ≤ p) (hp : 1 ≤ P) (hs : 1 ≤ S) (hd : S ≤ D)
    (he : 0 ≤ ε) (he' : (p+1:ℝ)*ε ≤ 1) (hD : ∀ j, q < j+m → S^q ≤ D^j) (j : ℕ) (hj : j ≤ q) :
    Op (translate q (jet A y) (x-y) j) (((q+1:ℝ)*4^q*2*P)*D^j) := by
  by_cases hm : j+m ≤ q
  · have ht := (ha j (hj.trans hq)).sub ((h.error he hq hm).mono he')
    rw [sub_sub_cancel] at ht
    apply ht.mono
    have h1 : 1 ≤ P*S^j := one_le_mul_of_one_le_of_one_le hp (one_le_pow₀ hs)
    have hq' : 1 ≤ (q+1:ℝ)*4^q :=
      one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ (by norm_num))
    calc
      _ ≤ 2*P*S^j := by linarith only [h1]
      _ ≤ ((q+1:ℝ)*4^q*2*P)*D^j := by
        have hg : 2 ≤ (q+1:ℝ)*4^q*2 := le_mul_of_one_le_left (by norm_num) hq'
        gcongr
  · exact high_translate_bound hb hx hy hq hs (hD _ (lt_of_not_ge hm))

/-- Compress without changing the final slot. One homogeneous coefficient
works simultaneously at every point where the discarded derivatives are small. -/
theorem truncate (A : Coeff p U H Z) (y : U → ℝ) (hb : Caps A y (2*P) S)
    (hy : vnorm y ≤ 1) (hq : q ≤ p) (hm : m ≤ q) (hp : 1 ≤ P) (hs : 1 ≤ S) (hd : S ≤ D)
    (he : 0 ≤ ε) (he' : (p+1:ℝ)*ε ≤ 1) (hD : ∀ j, q < j+m → S^q ≤ D^j) :
    ∃ B : Coeff q (Option U) H Z, ∀ x, vnorm x ≤ 1 → Caps A x P S → TailSmall A q m y x ε →
      Caps B (padVec x) (truncationFactor q * P) (4*D) ∧
      Op (atPower A x - atPower B (padVec x)) ((p+1:ℝ)*ε) := by
  obtain ⟨B,hB⟩ := homogenize_rep q (jet A y) (tailCoord U) (scalarCoord U) y
  refine ⟨B, fun x hx ha ht => ⟨?_,?_⟩⟩
  · have hh := homogenize_bound (R := (q+1:ℝ)*4^q*2*P) hB (scalarCoord_apply x)
      (by rw [tailCoord_apply]; exact hx) (scalarCoord_norm U) (tailCoord_op U)
      (by positivity) (hs.trans hd)
    rw [tailCoord_apply] at hh
    simpa only [truncationFactor,mul_assoc] using
      hh (translate_bound ht ha hb hx hy hq hp hs hd he he' hD)
  · rw [hB, direction_apply, tailCoord_apply, scalarCoord_apply, one_smul]
    exact ht.value he hq hm

end LogRank.ScaleModel
