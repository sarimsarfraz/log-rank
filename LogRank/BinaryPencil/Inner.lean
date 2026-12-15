module
public import LogRank.BinaryPencil.Walsh
public import LogRank.Ordered.Factors

/-! The binary inner product forces one bit per coordinate even if only Bob must recover the answer. -/
@[expose] public section
noncomputable section
namespace LogRank.BinaryPencil
open Finset
open scoped Classical Pointwise

variable {I : Type} [Fintype I]


open Matrix

def fourier (I : Type) [Fintype I] : Matrix (I → F) (I → F) ℝ :=
  Matrix.of fun x y => phase (x ⬝ᵥ y)

lemma gram_fourier :
    (fourier I)ᵀ * fourier I = diagonal (fun _ => (Fintype.card (I → F) : ℝ)) := by
  ext i j
  rw [Matrix.mul_apply,diagonal_apply]
  simp only [transpose_apply,fourier,of_apply,← phase_add,← dotProduct_add]
  by_cases h : i = j
  · subst j
    have hz : i+i = 0 := funext fun _ => CharTwo.add_self_eq_zero _
    simp [hz,phase]
  have hz : i+j ≠ 0 := by
    rw [Ne,add_eq_zero_iff_eq_neg,show -j = j from funext fun k => ZMod.neg_eq_self_mod_two _]
    exact h
  rw [ite_eq_right h,walsh_zero hz]

lemma full_fourier (I : Type) [Fintype I] : (fourier I).rank = 2^Fintype.card I := by
  have h := rank_mul_le_right (fourier I)ᵀ (fourier I)
  rw [gram_fourier,rank_diagonal] at h
  have hn : (Fintype.card (I → F) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply le_antisymm
  · simpa only [Fintype.card_fun,ZMod.card] using (fourier I).rank_le_card_width
  simpa [hn,Fintype.card_fun,ZMod.card] using h

theorem inner_lower {n : ℕ} (h : BobProtocol (fun x y : I → F => x ⬝ᵥ y) n) :
    Fintype.card I ≤ n := by
  have hr : (fourier I).rank ≤ 2^n := (h.map (fun z _ => phase z)).factors.rank_le
  rw [full_fourier] at hr
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hr

end LogRank.BinaryPencil
