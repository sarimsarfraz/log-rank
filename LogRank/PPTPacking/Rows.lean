module
public import LogRank.PPTPacking.Signs

/-!
# A one-way bit bound from signed secants on a sample of columns
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Packing
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y]
  {f : X → Y → Bool} {e : I → Y} {γ : ℝ}

def rowCost (r : ℕ) (γ : ℝ) :=
  log 2 + 2^26 * (log (2 + 2*(r:ℝ)))^3 / (log 2 * γ^2)

lemma rowCost_lower (r : ℕ) (γ : ℝ) : log 2 ≤ rowCost r γ := by
  have ht := log_nonneg (show (1:ℝ) ≤ 2 + 2*r by linarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)])
  have h₂ := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  exact le_add_of_nonneg_right (by positivity)

lemma rowCost_bound {r : ℕ} (hr : 1 ≤ r) (γ : ℝ) :
    log 2 + bound r r γ ≤ rowCost r γ := by
  have ht : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hp := log_nonneg (show 1 ≤ 2*(r:ℝ) by linarith)
  have h₂ := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have h := log_le_log (by positivity : (0:ℝ) < 2*r)
    (show 2*(r:ℝ) ≤ 2 + 2*r by linarith)
  unfold bound rowCost
  apply add_le_add_right
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_assoc,← pow_succ']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp h _) (by norm_num)

lemma split_rows (hd : Distinguishes f e) (i : I) (hγ : 0 < γ)
    (hs : LocalSecants (mark f e) γ) (b : Bool) :
    (((univ.image f).filter fun r => r (e i) = b).card : ℝ) ≤
      exp (bound (Fintype.card I) (Fintype.card I) γ) := by
  have : Nonempty I := ⟨i⟩
  let S := (univ.image f).filter fun r => r (e i) = b
  have he (r : ↥S) : ∃ x, f x = r.val := by
    obtain ⟨x,_,hx⟩ := mem_image.mp (mem_filter.mp r.property).1
    exact ⟨x,hx⟩
  choose a ha using he
  have hf (r : ↥S) : f (a r) (e i) = b := by
    rw [ha]
    exact (mem_filter.mp r.property).2
  have hA : (1:ℝ) ≤ Fintype.card I := Nat.one_le_cast.mpr Fintype.card_pos
  have h := packing hγ (fun r : ↥S => mark_unit f e (a r)) (hs.precomp a) hA
    (fun x y h => mark_gap hd i ((hf x).trans (hf y).symm)
      (fun h' => h (Subtype.ext ((ha x).symm.trans (h'.trans (ha y))))))
  rw [Fintype.card_coe] at h
  exact exp_of_log_card h

/-- An orientation bit handles pairs of antipodal sign rows. -/
theorem rows (hd : Distinguishes f e) (hγ : 0 < γ) (hs : LocalSecants (mark f e) γ) :
    log (univ.image f).card ≤ rowCost (Fintype.card I) γ := by
  by_cases hi : Nonempty I
  swap
  · have h : (univ.image f).card ≤ 1 := by
      refine card_le_one.mpr fun a ha b hb => ?_
      obtain ⟨x,_,rfl⟩ := mem_image.mp ha
      obtain ⟨y,_,rfl⟩ := mem_image.mp hb
      exact hd x y (fun i => (hi ⟨i⟩).elim)
    have hh := (log_nonneg (by norm_num : (1:ℝ) ≤ 2)).trans
      (rowCost_lower (Fintype.card I) γ)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h|h <;> simpa [h] using hh
  obtain ⟨i⟩ := hi
  have ht := split_rows hd i hγ hs true
  have hf := split_rows hd i hγ hs false
  have hc := card_filter_add_card_filter_not (s:=univ.image f) (fun r => r (e i) = true)
  simp only [Bool.not_eq_true] at hc
  let B := bound (Fintype.card I) (Fintype.card I) γ
  have h : ((univ.image f).card:ℝ) ≤ exp (log 2 + B) := by
    rw [exp_add,exp_log (by norm_num : (0:ℝ) < 2),two_mul,← hc,Nat.cast_add]
    exact add_le_add ht hf
  have hp : 0 < ((univ.image f).card:ℝ) ∨ (univ.image f).card = 0 := by
    rcases Nat.eq_zero_or_pos (univ.image f).card with hn|hn
    · exact Or.inr hn
    exact Or.inl (Nat.cast_pos.mpr hn)
  rcases hp with hp|hp
  · have h' := log_le_log hp h
    rw [log_exp] at h'
    exact h'.trans (rowCost_bound (Fintype.card_pos_iff.mpr ⟨i⟩) γ)
  rw [hp,Nat.cast_zero,log_zero]
  exact (log_nonneg (by norm_num : (1:ℝ) ≤ 2)).trans (rowCost_lower _ _)

end LogRank.PPT.Packing
