module
public import LogRank.ShortMoves.Kernel
public import LogRank.ShortMoves.Tilt

/-! A positive-product tilt gives a deterministic rectangle by maximizing a linear score. -/
@[expose] public section
noncomputable section
namespace LogRank.ShortMoves
open Finset
open scoped Classical Pointwise


open Real Entropy

variable {X Y Ω : Type} {S : Finset X} {T : Finset Y} {L : ℝ}

lemma threshold (w c : X → ℝ) (h : ∀ x, 0 ≤ w x ∧ w x ≤ L) (S : Finset X) :
    ∃ U ⊆ S, (∑ x ∈ S, w x * c x) ≤ L * ∑ x ∈ U, c x := by
  refine ⟨S.filter fun x => 0 ≤ c x,filter_subset _ _,?_⟩
  rw [sum_filter,mul_sum]
  refine sum_le_sum fun x _ => ?_
  split
  · exact mul_le_mul_of_nonneg_right (h _).2 ‹_›
  rw [mul_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (h _).1 (le_of_not_ge ‹_›)

theorem round (S : Finset X) (T : Finset Y) (c : X × Y → ℝ)
    (u : X → ℝ) (v : Y → ℝ) (hl : 0 ≤ L)
    (hu : ∀ x, 0 ≤ u x ∧ u x ≤ L) (hv : ∀ y, 0 ≤ v y ∧ v y ≤ L) :
    ∃ U ⊆ S, ∃ W ⊆ T,
      (∑ z ∈ S ×ˢ T, c z * (u z.1 * v z.2)) ≤ L^2 * ∑ z ∈ U ×ˢ W, c z := by
  obtain ⟨U,hU,hs⟩ := threshold u (fun x => ∑ y ∈ T, v y * c (x,y)) hu S
  obtain ⟨W,hW,ht⟩ := threshold v (fun y => ∑ x ∈ U, c (x,y)) hv T
  refine ⟨U,hU,W,hW,?_⟩
  rw [sum_product,sum_product,sq,mul_assoc]
  calc
    _ = ∑ x ∈ S, u x * ∑ y ∈ T, v y * c (x,y) := by
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun y _ => by ring
    _ ≤ L * ∑ x ∈ U, ∑ y ∈ T, v y*c (x,y) := hs
    _ ≤ _ := by
      rw [sum_comm,sum_comm (s := U) (t := W)]
      simp_rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ht hl

lemma exists_ge [Fintype Ω] (μ : Law Ω) (f : Ω → ℝ) : ∃ z, μ.E f ≤ f z := by
  obtain ⟨x,_⟩ := μ.exists_pos
  obtain ⟨z,_,hz⟩ := exists_max_image univ f ⟨x,mem_univ _⟩
  exact ⟨z,μ.E_le_of_forall_le fun y _ => hz y (mem_univ _)⟩

def penalty (R : ℕ) : ℝ := 8*((R:ℝ)+1)

def gap (R m : ℕ) : ℝ := 3+log (penalty R * ((m:ℝ)+1))

lemma gap_pos (R m : ℕ) : 0 ≤ gap R m := by
  have h := log_nonneg (show 1 ≤ penalty R*((m:ℝ)+1) by
    exact one_le_mul_of_one_le_of_one_le (by unfold penalty; linarith [Nat.cast_nonneg (α:=ℝ) R])
      (by simp))
  unfold gap; linarith

lemma gap_error (R m : ℕ) :
    penalty R * ((m:ℝ)*exp (-gap R m)) ≤ exp (-3) := by
  have hp : 0 < penalty R := by unfold penalty; positivity
  have hb : 0 < penalty R * ((m:ℝ)+1) := by positivity
  rw [← mul_assoc,gap,neg_add,exp_add,exp_neg (log _),exp_log hb,
    mul_left_comm (penalty R * _),← div_eq_mul_inv]
  exact mul_le_of_le_one_right (exp_pos _).le ((div_le_one hb).mpr
    (mul_le_mul_of_nonneg_left (by linarith) hp.le))

variable {Z : Type}

def score (M : Z → ℝ) (a : ℝ) (R : ℕ) (z : Z) : ℝ :=
  1 - if M z ≠ a then penalty R else 0

lemma sum_score (M : Z → ℝ) (a : ℝ) (R : ℕ) (U : Finset Z) (w : Z → ℝ) :
    (∑ z ∈ U, score M a R z * w z) = (∑ z ∈ U, w z) -
      penalty R * (∑ z ∈ U with M z ≠ a, w z) := by
  simp only [score,sub_mul,one_mul,ite_mul,zero_mul,sum_sub_distrib,← sum_filter,mul_sum]

lemma score_le (M : Z → ℝ) (a : ℝ) (R : ℕ) (U : Finset Z) :
    (∑ z ∈ U, score M a R z) ≤ U.card := by
  simpa using sum_le_sum (s := U) (g := fun _ => (1:ℝ))
    (fun z _ => show score M a R z ≤ 1 by
      unfold score penalty; split <;> linarith [Nat.cast_nonneg (α:=ℝ) R])

end LogRank.ShortMoves
