module
public import LogRank.PPTWedge.Transpose
public import LogRank.PPTWedge.Asymmetric

/-! A lower bound on the trace of the Gram matrix detects nonpositive rejection. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Wedge
open Matrix Finset Equiv
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

namespace Asym

variable {A B H S : Type}

variable [Fintype A] [Fintype B] [DecidableEq A]

lemma gram_contract (Y : Matrix A B ℂ) (h : (1 - Y * Yᴴ).PosSemidef) (x : A → ℂ) :
    sqSum (Yᴴ *ᵥ x) ≤ sqSum x := by
  have he := h.dotProduct_mulVec_nonneg x
  rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, dotProduct_sub] at he
  change 0 ≤ bracket x x - bracket x (Y *ᵥ Yᴴ *ᵥ x) at he
  rw [← bracket_adj, bracket_self, bracket_self] at he
  exact sub_nonneg.mp (Complex.nonneg_iff.mp he).1

lemma gram_mass (Y : Matrix A B ℂ) (h : (1 - Y * Yᴴ).PosSemidef) :
    mass Y ≤ Fintype.card B := by
  rw [mass_eq]
  calc
    _ ≤ ∑ _ : B, (1 : ℝ) := by
      refine sum_le_sum fun b _ => ?_
      let v := Y.col b
      have h₁ : ‖(Yᴴ *ᵥ v) b‖ ^ 2 ≤ sqSum (Yᴴ *ᵥ v) :=
        single_le_sum (f := fun i => ‖(Yᴴ *ᵥ v) i‖ ^ 2) (fun _ _ => by positivity) (mem_univ b)
      have h₂ := h₁.trans (gram_contract Y h v)
      rw [show (Yᴴ *ᵥ v) b = bracket v v from rfl, bracket_norm] at h₂
      change sqSum v ≤ 1
      nlinarith
    _ = _ := by simp

variable [Fintype H] [DecidableEq H]

def witness (H : Type) [Fintype H] := kernel (embed (three H)) (embed (two H))

omit [DecidableEq H] in
lemma witness_entry (a : Three H) :
    ∃ (b : Two H) (t : H × Unit), ‖witness H (a,b) t‖ ^ 2 = 1 / 3 := by
  have hin : Function.Injective ((order a 1) ∘ (Fin.castSucc : Fin 2 → Fin 3)) :=
    (order_injective _ _).comp (Fin.castSucc_injective 2)
  obtain ⟨b, σ, hσ⟩ := order_exists hin
  refine ⟨b, (order a 1 2,()), ?_⟩
  rw [← Complex.norm_conj]
  simpa only [witness, kernel, of_apply, map_sum, map_mul, starRingEnd_self_apply, mul_comm] using
    overlap_third a b σ hσ

omit [DecidableEq H] in
lemma witness_mass : (Fintype.card (Three H) : ℝ) / 3 ≤ mass (witness H) := by
  rw [mass_eq, sum_comm, Fintype.sum_prod_type]
  calc
    _ = ∑ _ : Three H, (1 / 3 : ℝ) := by simp; ring
    _ ≤ _ := by
      refine sum_le_sum fun a _ => ?_
      obtain ⟨b,t,hbt⟩ := witness_entry a
      rw [← hbt]
      refine le_trans ?_ (single_le_sum (f := fun x => ∑ y, ‖witness H (a,x) y‖ ^ 2)
        (fun _ _ => by positivity) (mem_univ b))
      exact single_le_sum (f := fun y => ‖witness H (a,b) y‖ ^ 2)
        (fun _ _ => by positivity) (mem_univ t)

lemma triple_many {n : ℕ} (hn : 7 ≤ n) : 3 * n < n.choose 3 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have h₂ : 3 ≤ n.choose 2 := (show 3 ≤ (7 : ℕ).choose 2 by decide).trans (Nat.choose_le_choose 2 hn)
    rw [Nat.choose_succ_succ n 2, show Nat.succ 2 = 3 from rfl]
    omega

lemma not_pt (h : 7 ≤ Fintype.card H) : ¬ (pt (1 - test H)).PosSemidef := by
  intro hp
  have hg : (1 - witness H * (witness H)ᴴ).PosSemidef :=
    rejection_kernel _ _ (isometry _) (isometry _) hp
  have hm := (witness_mass (H := H)).trans (gram_mass _ hg)
  rw [dimension, Fintype.card_fin, Fintype.card_prod, Fintype.card_unit, mul_one] at hm
  have hlt : (3 : ℝ) * Fintype.card H < ((Fintype.card H).choose 3 : ℝ) := by
    exact_mod_cast triple_many h
  linarith

end Asym
end LogRank.PPT.Wedge
