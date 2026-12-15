module

public import LogRank.Range.Expansion
public import LogRank.Range.Trees
public import LogRank.Rank

/-! The finite-range corollary, including arbitrary complex values. -/
@[expose] public section
noncomputable section
open scoped Classical
open Matrix Finset
namespace LogRank

theorem complex_rank_identity {G : Type} [AddCommGroup G] [Fintype G] (f : G → ℂ) :
    (complexMatrix f).rank = complexSparsity f := by
  let W : Matrix (AddChar G ℂ) G ℂ := Matrix.of fun s x => s x
  let D := diagonal (complexCoeff f)
  have hfac : complexMatrix f = Wᵀ * D * W := by
    ext x y
    change f (x + y) = _
    rw [complex_inversion f (x + y), Matrix.mul_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [AddChar.map_add_eq_mul, show (Wᵀ * D) x s = W s x * complexCoeff f s from
      Matrix.mul_diagonal (complexCoeff f) Wᵀ x s]
    change complexCoeff f s * (s x * s y) = s x * complexCoeff f s * s y
    ring
  have hW : W.rank = Fintype.card (AddChar G ℂ) :=
    LinearIndependent.rank_matrix (M := W) (AddChar.linearIndependent G ℂ)
  have ht : Wᵀ.rank = Fintype.card (AddChar G ℂ) := W.rank_transpose.trans hW
  have hd : D.rank = complexSparsity f := by
    simp [D, rank_diagonal, Fintype.card_subtype, complexSparsity]
  rw [hfac, ← hd]
  refine le_antisymm ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _)) ?_
  have h₁ := rank_mul_ge Wᵀ D
  have h₂ := rank_mul_ge (Wᵀ * D) W
  omega

theorem real_rank_identity {G : Type} [AddCommGroup G] [Fintype G] (f : G → ℝ) :
    (Matrix.of fun x y => f (x + y)).rank = complexSparsity (fun x => (f x : ℂ)) :=
  (rank_complexify _).symm.trans (complex_rank_identity (fun x => (f x : ℂ)))

private lemma bound_recoding {r b s : ℕ} {ε η : ℝ} (hη : 0 < η)
    (h : (b:ℝ) * η ≤ ε) (hs : s ≤ (r + 1) ^ b + 1) :
    (s : ℝ) ^ η ≤ 2 ^ η * (1 + (r:ℝ)) ^ ε := by
  have hr : 1 ≤ 1 + (r:ℝ) := by simp
  have hh : (s : ℝ) ≤ 2 * (1 + (r:ℝ)) ^ b := by
    have hp : (s : ℝ) ≤ ((r:ℝ) + 1) ^ b + 1 := by exact_mod_cast hs
    rw [add_comm (r:ℝ)] at hp
    linarith [one_le_pow₀ hr (n := b)]
  refine (Real.rpow_le_rpow (by positivity) hh hη.le).trans ?_
  rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast_mul (by positivity)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr h) (by positivity)

theorem finite_range_of_abelian (ha : AbelianSubpower) : FiniteRangeSubpower := by
  intro b ε hε
  let η := ε / ((b:ℝ) + 1)
  have hη : 0 < η := by unfold η; positivity
  have hh : (b:ℝ) * η ≤ ε := by
    calc
      _ ≤ ((b:ℝ) + 1) * η := by gcongr; linarith
      _ = _ := mul_div_cancel₀ _ (by positivity)
  obtain ⟨C, hC, hA⟩ := ha η hη
  refine ⟨((b:ℝ) + 1) * (C * 2 ^ η), by positivity, ?_⟩
  intro G _ _ f hb
  let T := univ.image f
  let B := C * (2:ℝ)^η * (1 + (complexSparsity f:ℝ))^ε
  have ht (v : ℂ) : CharacterTree (fun x => decide (f x = v)) ⌊B⌋₊ := by
    obtain ⟨k, hk, hcost, _⟩ := hA G (Range.levelSet f v)
    apply hk.mono
    apply Nat.le_floor
    unfold B
    rw [mul_assoc]
    exact hcost.trans (mul_le_mul_of_nonneg_left
      (bound_recoding hη hh (Range.levelSet_bound f v b hb)) hC.le)
  have hT := value_tree_of_levels f ht
  have hcost : ((T.card * ⌊B⌋₊ : ℕ) : ℝ) ≤
      ((b:ℝ) + 1) * (C * 2 ^ η) * (1 + (complexSparsity f:ℝ))^ε := by
    rw [Nat.cast_mul, mul_assoc]
    have hc : (T.card:ℝ) ≤ (b:ℝ) := by exact_mod_cast hb
    exact mul_le_mul (show (T.card:ℝ) ≤ b + 1 by linarith)
      (Nat.floor_le (by unfold B; positivity : 0 ≤ B)) (by positivity) (by positivity)
  refine ⟨_, hT, hcost, hT.protocol, ?_⟩
  rw [complex_rank_identity, Nat.cast_mul, Nat.cast_ofNat, mul_assoc 2]
  exact mul_le_mul_of_nonneg_left hcost (by norm_num)

end LogRank
