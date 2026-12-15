module
public import LogRank.Fractional.Margin.Means

/-!
# A finite approximation count for means

At least half the t-tuples approximate the mean to within squared
distance c²N when the vectors have squared norm at most N and tc² ≥ 2.
The proof sums squared errors directly over the finite type of tuples.
-/
@[expose] public section
noncomputable section
namespace LogRank.Fractional.Margin
open Finset Real
open scoped Classical RealInnerProductSpace

variable {I : Type} [Fintype I]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

lemma sum_norm_add_sq (f : I → V) (hf : ∑ i, f i = 0) (v : V) :
    ∑ i, ‖f i + v‖^2 = ∑ i, ‖f i‖^2 + (Fintype.card I:ℝ) * ‖v‖^2 := by
  simp_rw [norm_add_sq_real]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← sum_inner,hf,inner_zero_left,
    mul_zero,add_zero,sum_const,card_univ,nsmul_eq_mul]

lemma sum_sample_variance (f : I → V) (hf : ∑ i, f i = 0) {N : ℝ}
    (hn : ∑ i, ‖f i‖^2 ≤ (Fintype.card I:ℝ) * N) (t : ℕ) :
    ∑ x : Fin t → I, ‖∑ i, f (x i)‖^2 ≤ (Fintype.card I:ℝ)^t * t * N := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (t+1) => I)),Fintype.sum_prod_type,sum_comm]
    simp only [Fin.consEquiv,Equiv.coe_fn_mk,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
    simp_rw [sum_norm_add_sq f hf]
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,
      Fintype.card_fin,Nat.cast_pow,← mul_sum]
    refine (add_le_add (mul_le_mul_of_nonneg_left hn (by positivity))
      (mul_le_mul_of_nonneg_left ih (by positivity))).trans_eq ?_
    rw [Nat.cast_succ,pow_succ]
    ring

variable [Nonempty I] {N c : ℝ}

lemma sample_variance (f : I → V) (hf : ∀ i, ‖f i‖^2 ≤ N) (t : ℕ) (ht : 0 < t) :
    ∑ x : Fin t → I, (t:ℝ)^2 * ‖avg (fun i => f (x i)) - avg f‖^2 ≤
      (Fintype.card I:ℝ)^t * t * N := by
  let : Nonempty (Fin t) := ⟨⟨0,ht⟩⟩
  have hv : ∑ i, ‖f i - avg f‖^2 ≤ (Fintype.card I:ℝ) * N := by
    rw [variance_identity]
    exact (sub_le_self _ (by positivity)).trans
      ((sum_le_sum (fun i _ => hf i)).trans_eq (by rw [sum_const,card_univ,nsmul_eq_mul]))
  refine le_trans ?_ (sum_sample_variance _ (avg_difference f) hv t)
  refine le_of_eq (sum_congr rfl fun x _ => ?_)
  rw [← norm_smul_sq,smul_sub,sum_sub_distrib,← avg_sum (fun i => f (x i)),
    sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,Fintype.card_fin]

def goodSamples (f : I → V) (N c : ℝ) (t : ℕ) :=
  univ.filter fun x : Fin t → I => ‖avg (fun i => f (x i)) - avg f‖^2 < c^2*N

lemma many_good_samples (f : I → V) (hf : ∀ i, ‖f i‖^2 ≤ N) (hN : 0 < N)
    (t : ℕ) (ht : 2 ≤ (t:ℝ) * c^2) :
    (Fintype.card I)^t ≤ 2 * (goodSamples f N c t).card := by
  have ht' : 0 < t := Nat.pos_of_ne_zero (fun h => by subst t; norm_num at ht)
  let g (x : Fin t → I) := (t:ℝ)^2 * ‖avg (fun i => f (x i)) - avg f‖^2
  let B := (goodSamples f N c t)ᶜ
  have hb (x : Fin t → I) (hx : x ∈ B) : 2 * t * N ≤ g x := by
    have hx' : c^2*N ≤ ‖avg (fun i => f (x i)) - avg f‖^2 := le_of_not_gt fun h =>
      mem_compl.mp hx (mem_filter.mpr ⟨mem_univ _,h⟩)
    calc
      _ ≤ ((t:ℝ)*c^2)*t*N := by gcongr
      _ = (t:ℝ)^2*(c^2*N) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hx' (sq_nonneg _)
  have h : 2 * B.card ≤ Fintype.card I ^ t := by
    suffices h : 2 * (B.card:ℝ) ≤ (Fintype.card I:ℝ)^t by exact_mod_cast h
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < (t:ℝ)*N)
    have hs := (sum_le_sum hb).trans
      ((sum_le_sum_of_subset_of_nonneg (subset_univ B)
        (fun x _ _ => by unfold g; positivity)).trans (sample_variance f hf t ht'))
    rw [sum_const,nsmul_eq_mul] at hs
    linarith only [hs]
  unfold B at h
  rw [card_compl,Fintype.card_fun,Fintype.card_fin] at h
  omega

end LogRank.Fractional.Margin
