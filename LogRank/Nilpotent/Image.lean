module

public import LogRank.Nilpotent.Records
public import LogRank.GroupFourier.ImageIndex

/-! A logarithmic image bound from nilpotency and eigenvalue orders. -/
@[expose] public section
noncomputable section
open scoped Classical Matrix
open Finset LogRank.GroupEntropy LogRank.GroupEntropy.Table
namespace LogRank.Nilpotent

lemma bits_pow (m n : ℕ) : bits (m ^ n) = bits m * n := by
  rw [bits,bits,Nat.cast_pow,Real.log_pow]
  ring

lemma card_le_bits {k m : ℕ} (hk : 2 ^ k ≤ m) : (k : ℝ) ≤ bits m := by
  have h := bits_mono (by positivity) hk
  rw [bits_pow, show bits 2 = 1 by
    rw [bits,Nat.cast_two]; exact div_self (Real.log_pos (by norm_num)).ne', one_mul] at h
  exact h

variable {G A : Type} [Group G] [Fintype G] [Fintype A]

omit [Fintype G] in
lemma words_bits (X : Finset G) (c m : ℕ) (h : 2 ^ X.card ≤ m) :
    ((words X c).card : ℝ) ≤ ∑ i ∈ range c, bits m ^ i := by
  have hs := Nat.cast_le (α := ℝ) |>.mpr (words_card X c)
  rw [Nat.cast_sum] at hs
  refine hs.trans (sum_le_sum fun i _ => ?_)
  rw [Nat.cast_pow]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (card_le_bits h) _

/-- No rationality hypothesis is needed after bounding the individual
eigenvalue orders. The class zero case is included as well. -/
theorem image_bound_of_order (P : Table G A) (a : A) (c m : ℕ)
    (hn : Subgroup.upperCentralSeries G c = ⊤)
    (he : ∀ (g : G) (z : ℂ) (v : Fin (P.dim a) → ℂ), v ≠ 0 →
      (P.rep a).mat g *ᵥ v = z • v → orderOf z ≤ m) :
    bits (P.imageSize a) ≤ bits (P.dim a * m) *
      ∑ i ∈ range c, bits (P.dim a) ^ i := by
  let U := P.rep a
  let : Nonempty (Fin (P.dim a)) := ⟨⟨0, P.pos a⟩⟩
  obtain ⟨v,hv,h⟩ := choose_line hn U
  have hJ : (line U v).index ≤ P.dim a := by
    simpa only [Fintype.card_fin] using index_line_le hv h
  obtain ⟨X,hX,hcov⟩ := generators hn (line U v)
  have ho : Nat.card (orbit U v) ≤ P.dim a * m :=
    (orbit_size hv (fun g z => he g z v hv)).trans (Nat.mul_le_mul_right _ hJ)
  have h₀ : 0 < Nat.card (orbit U v) := by
    let : Nonempty (orbit U v) := ⟨⟨act U 1 v, 1, rfl⟩⟩
    exact Nat.card_pos
  have hi : 0 < P.imageSize a := by rw [imageSize_eq]; exact Subgroup.index_pos
  have hs : P.imageSize a ≤ (P.dim a * m) ^ (words X c).card :=
    (records_bound hn (detects P a hv) hcov).trans (Nat.pow_le_pow_left ho _)
  have hl := bits_mono hi hs
  rw [bits_pow] at hl
  exact hl.trans (mul_le_mul_of_nonneg_left (words_bits X c _ (hX.trans hJ))
    (bits_nn (h₀.trans_le ho)))

theorem image_bound (P : Table G A) (a : A) (c r : ℕ) (_hc : 1 ≤ c)
    (hn : Subgroup.upperCentralSeries G c = ⊤)
    (he : ∀ (g : G) (z : ℂ) (v : Fin (P.dim a) → ℂ), v ≠ 0 →
      (P.rep a).mat g *ᵥ v = z • v → IsOfFinOrder z ∧ orderOf z ≤ 2 * r ^ 2) :
    bits (P.imageSize a) ≤ bits (2 * P.dim a * r ^ 2) *
      ∑ i ∈ range c, bits (P.dim a) ^ i := by
  rw [mul_comm 2, mul_assoc (P.dim a)]
  exact image_bound_of_order P a c _ hn fun g z v hv h => (he g z v hv h).2

end LogRank.Nilpotent
