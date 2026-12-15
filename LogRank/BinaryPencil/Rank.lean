module
public import LogRank.BinaryPencil.Polynomial
public import LogRank.BinaryPencil.Recovery

/-! Rank bound for the real phase sum, independently of any degree hypothesis. -/
@[expose] public section
noncomputable section
namespace LogRank.BinaryPencil
open Finset
open scoped Classical Pointwise

variable {I U V X Y : Type} [Fintype I] [Fintype U] [Fintype V]


open Matrix Module

lemma column_code (M : Matrix U V F) {s : ℕ} (hs : M.rank ≤ s) (v : Y → V → F) :
    ∃ (enc : Y → Fin s → Bool) (dec : (Fin s → Bool) → (U → F)),
      ∀ y, dec (enc y) = M *ᵥ v y := by
  let W := (toLin' M).range
  have h : finrank F W ≤ s := (rank_lin M).symm.le.trans hs
  obtain ⟨p⟩ : Nonempty ((Fin (finrank F W) → Bool) ↪ (Fin s → Bool)) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_bool]
    exact Nat.pow_le_pow_right (by decide) h
  let e := (wordSpace W).toEmbedding.trans p
  let u (y : Y) : W := ⟨_,v y,rfl⟩
  refine ⟨fun y => e (u y),fun t => (Function.invFun e t).val,?_⟩
  intro y
  exact congrArg Subtype.val (Function.leftInverse_invFun e.injective (u y))

lemma phase_add (a b : F) : phase (a+b) = phase a * phase b := by
  rcases bit_cases a with rfl|rfl
  · simp [phase]
  rcases bit_cases b with rfl|rfl
  · simp [phase]
  rw [CharTwo.add_self_eq_zero]
  simp [phase]

theorem phase_rank : PhaseRank := by
  intro I U V X Y _ _ _ _ A u v p q s a hs
  choose enc dec he using fun z => column_code (A z) (hs z) v
  let J := (I → F) × (Fin s → Bool)
  let L : Matrix X J ℝ := Matrix.of fun x i =>
    a i.1 * phase (u x ⬝ᵥ dec i.1 i.2 + p x i.1)
  let R : Matrix J Y ℝ := Matrix.of fun i y =>
    if enc i.1 y = i.2 then phase (q y i.1) else 0
  have hm : (Matrix.of fun x y => ∑ z, a z * phase (exponent A u v p q x y z)) = L*R := by
    ext x y
    rw [of_apply,Matrix.mul_apply,Fintype.sum_prod_type]
    refine sum_congr rfl fun z _ => ?_
    simp only [L,R,of_apply,mul_ite,mul_zero,Fintype.sum_ite_eq,he]
    rw [exponent,phase_add _ (q y z),mul_assoc]
  rw [hm]
  refine (rank_mul_le_left _ _).trans (L.rank_le_card_width.trans ?_)
  simp only [J,Fintype.card_prod,Fintype.card_fun,ZMod.card,Fintype.card_fin,
    Fintype.card_bool,pow_add,le_refl]

end LogRank.BinaryPencil
