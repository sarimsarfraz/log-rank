module
public import LogRank.Fractional.Sparse.Slots

/-!
# Number of initial containers

The bound is uniform in the group and both domain sizes.
-/
@[expose] public section
noncomputable section
namespace LogRank.Fractional.Sparse
open Finset Margin
open scoped Classical

def expansion (δ : ℝ) := (δ⁻¹)^4 * ((δ/4)⁻¹)^rounds δ
def colCap (δ : ℝ) := 2 * (expansion δ)^rounds δ
def coverCap (δ : ℝ) := ⌈2 * (δ⁻¹)^2 * (colCap δ)^2⌉₊

lemma coverCap_pos {δ : ℝ} (hd : 0 < δ) : 1 ≤ coverCap δ := by
  apply Nat.ceil_pos.mpr
  unfold colCap expansion
  positivity

variable {G : Type} [Group G] {A B X D : Finset G} {N δ : ℝ}

lemma expansion_bound (h : Popular A B N δ) (hp : ProfileData A B X D N δ) :
    ((differences B).card:ℝ) ≤ expansion δ * X.card := by
  have hd := h.pos
  have hd' : (δ/4)^rounds δ ≠ 0 := by positivity
  calc
    _ ≤ (δ⁻¹)^3*N := by
      rw [inv_pow,← div_eq_inv_mul,le_div_iff₀ (by positivity),mul_comm]
      exact few_differences h
    _ = expansion δ * ((δ/4)^rounds δ * (δ*N)) := by
      rw [expansion,inv_pow,inv_pow,inv_pow]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hp.large (by unfold expansion; positivity)

variable [Fintype G]

lemma col_bound (h : Popular A B N δ) (hp : ProfileData A B X D N δ) :
    ((cols (period D) B).card:ℝ) ≤ colCap δ := by
  have he : ((cols (period D) B).card:ℝ) * (X.card:ℝ)^rounds δ ≤
      2 * ((differences B).card:ℝ)^rounds δ := by exact_mod_cast cols_pack h hp
  have hx : 0 < (X.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hp.profile.nonempty)
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < (X.card:ℝ)^rounds δ)
  rw [colCap,mul_assoc,← mul_pow]
  exact he.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (expansion_bound h hp) _) (by norm_num))

lemma slot_bound (h : Popular A B N δ) (hp : ProfileData A B X D N δ) :
    (slots (period D) A B).card ≤ coverCap δ := by
  let K := period D
  let m := ((rows K A).card:ℝ)
  let n := ((cols K B).card:ℝ)
  have hm : m * Fintype.card K ≤ (D.card:ℝ) := by unfold m; exact_mod_cast rows_card hp.contains
  have hn : (B.card:ℝ) ≤ n * Fintype.card K := by unfold n; exact_mod_cast cols_card K B
  have hd := h.pos
  have hp' : δ * (m * Fintype.card K) ≤ 2*N :=
    (mul_le_mul_of_nonneg_left hm hd.le).trans hp.small
  have hx : m * δ^2 ≤ 2*n := by
    refine le_of_mul_le_mul_right ?_ h.scale
    have h₁ := mul_le_mul_of_nonneg_left (h.both.2.trans hn) (by unfold m; positivity : 0 ≤ δ*m)
    have h₂ := mul_le_mul_of_nonneg_right hp' (by unfold n; positivity : 0 ≤ n)
    linarith only [h₁,h₂]
  rw [slots,card_product]
  refine Nat.cast_le (α := ℝ) |>.mp ?_
  rw [Nat.cast_mul]
  change m*n ≤ _
  refine le_trans ?_ (Nat.le_ceil _)
  calc
    _ ≤ 2 * (δ⁻¹)^2 * n^2 := by
      rw [inv_pow,mul_assoc,← div_eq_inv_mul,← mul_div_assoc,le_div_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right hx (by unfold n; positivity : 0 ≤ n)]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (col_bound h hp) _) (by positivity)

end LogRank.Fractional.Sparse
