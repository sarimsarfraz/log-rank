module
public import LogRank.MonoidHeat.Spec
public import LogRank.Heat.Weak

/-!
# Recovering a separated letter

The observation channel can be arbitrary. A bound on the affinity of
its output laws for distinct retained inputs suffices for the same
truncated-surprise estimate used in the group case.
-/

@[expose] public section
noncomputable section
namespace LogRank.MonoidHeat
open Entropy Entropy.Law Finset Real
open Heat (heavy_surprise light_surprise info posterior E_fiber E_posterior posterior_eq truncH)
open GroupEntropy (aff corr)
open scoped Classical

variable {M : Type} [Fintype M] {L : ℝ} {F : Finset M} {W : M → Law M}

lemma corr_divergence {q : Law M} {a : M} (h : (W a).AC q) :
    0 < corr (W a) q ∧ -2 * log (corr (W a) q) ≤ (W a).KL q :=
  ⟨GroupEntropy.corr_pos _ _ h, GroupEntropy.corr_kl _ _ h⟩

lemma trunc_forecast (p q : Law M)
    (hsep : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → aff (W a) (W b) ≤ exp (-L))
    (hac : ∀ a, 0 < p a → (W a).AC q) :
    p.E (fun a => min (-log (p a)) L) ≤
      p.E (fun a => (W a).KL q) + 3 + p.prob (· ∉ F) * L := by
  let T := F.filter (fun a => 2 * exp (-L) ≤ corr (W a) q ^ 2)
  have ht : T ⊆ F := filter_subset _ _
  have hc : ∑ a ∈ T, corr (W a) q ^ 2 ≤ 2 :=
    GroupEntropy.heavy_corr W q.nn q.total.le T (exp_pos (-L)).le
      (fun x hx y hy => hsep x (ht hx) y (ht hy)) (fun _ h => (mem_filter.mp h).2)
  have hpt (a : M) :
      p a * min (-log (p a)) L ≤ p a * (W a).KL q + p a +
        (if a ∈ T then corr (W a) q ^ 2 else 0) + (if a ∉ F then p a else 0) * L := by
    have hnn : 0 ≤ (if a ∈ T then corr (W a) q ^ 2 else 0) := by split <;> positivity
    rcases (p.nn a).eq_or_lt with hp | hp
    · simp only [← hp, zero_mul, add_zero, zero_add, ite_self]
      exact hnn
    obtain ⟨ha,hb⟩ := corr_divergence (W := W) (a := a) (hac a hp)
    by_cases hf : a ∈ F
    · rw [ite_eq_right (not_not.mpr hf), zero_mul, add_zero]
      by_cases h : a ∈ T
      · rw [ite_eq_left h]
        linarith [heavy_surprise (L := L) hp ha hb]
      have hl : corr (W a) q ^ 2 < 2 * exp (-L) :=
        lt_of_not_ge fun he => h (mem_filter.mpr ⟨hf,he⟩)
      rw [ite_eq_right h, add_zero]
      linarith only [mul_le_mul_of_nonneg_left
        ((min_le_right (-log (p a)) L).trans (light_surprise ha hb hl)) hp.le]
    rw [ite_eq_left hf]
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hp.le).trans
      (le_add_of_nonneg_left (add_nonneg (add_nonneg
        (mul_nonneg hp.le (KL_nonneg (hac a hp))) hp.le) hnn))
  have hs := sum_le_sum (s := univ) fun a _ => hpt a
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, p.total,
    sum_ite_mem, univ_inter, ← sum_mul] at hs
  apply hs.trans
  refine add_le_add ?_ (le_of_eq (congrArg (· * L) ?_))
  · simp only [E]
    linarith only [hc]
  unfold prob
  exact sum_congr rfl fun i _ => by by_cases hi : i ∈ F <;> simp [hi]

variable {Ω B : Type} [Fintype Ω]

theorem trunc_info_separated (μ : Law Ω) (Y : Ω → B) (A : Ω → M)
    (hsep : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → aff (W a) (W b) ≤ exp (-L)) :
    truncH μ Y A L ≤ info μ Y (fun x => W (A x)) + 3 +
      (μ.push A).prob (· ∉ F) * L := by
  let K (x) := W (A x)
  let p (x) := (posterior μ Y x).push A
  let q (x) := (posterior μ Y x).bind K
  have hac (x : Ω) (a) (ha : 0 < p x a) : (W a).AC (q x) := by
    obtain ⟨y,hy,rfl⟩ := (push_pos_iff _ A _).mp ha
    exact ac_bind (posterior μ Y x) K hy
  have h := μ.E_mono fun x _ => trunc_forecast (p x) (q x) hsep (hac x)
  rw [E_add, E_add,E_const,E_mul_right] at h
  have h₁ : μ.E (fun x => (p x).E (fun a => min (-log (p x a)) L)) = truncH μ Y A L := by
    simp only [p,E_push]
    exact E_fiber μ Y (fun x y => min (-log ((posterior μ Y x).push A (A y))) L)
      (fun x y _ _ he => by rw [posterior_eq μ Y he])
  have h₂ : μ.E (fun x => (p x).E (fun a => (W a).KL (q x))) = info μ Y K := by
    simp only [p,E_push]
    exact E_fiber μ Y (fun x y => (K y).KL (q x))
      (fun x y _ _ he => by unfold q; rw [posterior_eq μ Y he])
  have h₃ : μ.E (fun x => (p x).prob (· ∉ F)) = (μ.push A).prob (· ∉ F) := by
    simp only [p,prob_E,E_push,E_posterior]
  rwa [h₁,h₂,h₃] at h


variable [AddCommMonoid M] {η : Law M} {K : ℝ} {t : ℕ}

theorem recovery (μ : Law Ω) (Y : Ω → B) (A : Ω → M)
    (hK : 1 ≤ K) (hsep : Separated η K) (ht : K ≤ (t:ℝ)) (ht' : (t:ℝ) ≤ K^3)
    (hdom : ∀ a, μ.push A a ≤ K ^ (1/100:ℝ) * η a) :
    truncH μ Y A (log K/10) ≤ info μ Y (fun x => shift (p η t) (A x)) + 4 := by
  obtain ⟨S, hs, h⟩ := hsep t ht ht'
  have hK' := zero_lt_one.trans_le hK
  have hl : (μ.push A).prob (· ∉ S) ≤ K ^ (-(1:ℝ)) := by
    calc
      _ ≤ K ^ (1/100:ℝ) * η.prob (· ∉ S) := by
        simp only [prob_E]
        exact (μ.push A).E_dom η hdom (fun x => by split <;> norm_num)
      _ ≤ K ^ (1/100:ℝ) * K ^ (-(5:ℝ)) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      _ ≤ _ := by
        rw [← rpow_add hK']
        exact rpow_le_rpow_of_exponent_le hK (by norm_num)
  rw [rpow_neg hK'.le,rpow_one] at hl
  have he : (μ.push A).prob (· ∉ S) * (log K / 10) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right hl (div_nonneg (log_nonneg hK) (by norm_num))).trans ?_
    rw [inv_mul_le_iff₀ hK']
    linarith only [log_le_sub_one_of_pos hK', hK]
  rw [show -log K/10 = -(log K/10) by ring] at h
  refine (trunc_info_separated (W := shift (p η t)) μ Y A h).trans ?_
  linarith only [he]

end LogRank.MonoidHeat
