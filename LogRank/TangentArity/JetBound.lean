module
public import LogRank.TangentArity.Smoothing

/-! The complete collection of partial-contraction bounds controls the tilted second moment. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Transport
open Real Finset Entropy Entropy.Law
open ScaleTransfer ScaleTransfer.Coord
open scoped Classical Matrix ComplexConjugate

variable {A I : Type} [Fintype A] [Fintype I] [DecidableEq A] [DecidableEq I]
  {L : ℕ} {f : (A → I) → ℂ} {H B : ℝ} {S : Finset A}

def JetBound (f : (A → I) → ℂ) (H B : ℝ) : Prop :=
  ∀ S : Finset A, S.Nonempty → ∀ x : Ball I, cnorm (jet f S x.val) ≤ H * B^S.card

omit [Fintype A] [DecidableEq A] in
lemma sum_powers (T : Finset A) (r : ℝ) : ∑ U ∈ T.powerset, r^U.card = (r+1)^T.card := by
  simpa only [one_pow,mul_one] using sum_pow_mul_eq_add_pow r 1 T

lemma degree_sum {n : ℕ} {r : ℝ} (hr : 0 ≤ r) (hn : (n:ℝ)*r ≤ 1/2) :
    (r+1)^n ≤ 2 := by
  refine (pow_le_pow_left₀ (by positivity) (add_one_le_exp r) n).trans ?_
  rw [← exp_nat_mul]
  refine (exp_le_exp.mpr hn).trans ((exp_bound_div_one_sub_of_interval
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).trans ?_)
  norm_num

theorem JetBound.second (h : JetBound f H B) (hS : S.Nonempty)
    (hL : 0 < L) (hc : 16*Fintype.card A*B^2 ≤ (L:ℝ)) (x : Ball I) :
    ((tilt L x).samples A).E (fun z => cnorm (part f S (point ∘ z))^2) ≤
      (2*H*B^S.card)^2 := by
  let r := 8/(L:ℝ)*B^2
  have hr : 0 ≤ r := by unfold r; positivity
  have hm : (Sᶜ.card:ℝ)*r ≤ 1/2 := by
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) hr).trans ?_
    unfold r
    field_simp
    linarith only [hc]
  rw [smooth_sq f S x hL]
  calc
    _ ≤ ∑ T ∈ Sᶜ.powerset, r^T.card * (H * B^S.card)^2 := by
      refine sum_le_sum fun T hT => ?_
      have hd : Disjoint S T := disjoint_left.mpr fun i hi ht =>
        (mem_compl.mp (mem_powerset.mp hT ht)) hi
      have hw := h (S ∪ T) (hS.mono subset_union_left) x
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (cnorm_nn _) hw 2)
        (by positivity : 0 ≤ (8/(L:ℝ))^T.card)).trans (le_of_eq ?_)
      rw [card_union_of_disjoint hd,pow_add]
      unfold r
      rw [mul_pow (8/(L:ℝ)),pow_right_comm B 2]
      ring
    _ ≤ _ := by
      rw [← sum_mul,sum_powers]
      refine (mul_le_mul_of_nonneg_right (degree_sum hr hm) (sq_nonneg _)).trans ?_
      nlinarith only [sq_nonneg (H*B^S.card)]

theorem cost_sample (x : Ball I) (L : ℕ) (A : Type) [Fintype A] [DecidableEq A] :
    cost ((tilt L x).samples A) ((base I L).samples A) ≤ exp (↑(Fintype.card A*L : ℕ)) := by
  rw [cost_samples,Nat.cast_mul,exp_nat_mul]
  exact pow_le_pow_left₀ (cost_nn _ _) (cost_tilt x L) _

end LogRank.TangentArity.Transport

