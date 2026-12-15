module
public import LogRank.Fractional.Products
public import LogRank.TwoThirds.Descent
public import LogRank.Solvable

/-!
# Protocol transfer when every product is popular

The cost is expressed in terms of the rank on the two input sets.
This result uses an ambient-size popularity hypothesis, with no holes.
-/
@[expose] public section
noncomputable section
namespace LogRank.Fractional
open Finset Matrix Real
open scoped Classical

variable {G : Type} [Group G] [Fintype G] {r : ℕ} {δ : ℝ}

omit [Fintype G] in
lemma sign_rank_pos (f : G → Bool) {A B : Finset G} (ha : A.Nonempty) (hb : B.Nonempty) :
    1 ≤ rankOn (productMatrix f) A B := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  obtain ⟨S,_,hs,h⟩ := basis_exists (productMatrix f) A B
  obtain ⟨c,hc⟩ := h x hx
  have he := hc y hy
  rw [← hs]
  by_contra! hz
  rw [card_eq_zero.mp (by omega : S.card = 0),sum_empty] at he
  change sign (f (x*y)) = 0 at he
  unfold sign at he
  split at he <;> norm_num at he

lemma log_rank_budget (hr : 1 ≤ r) (hd : 0 < δ) (hd' : δ ≤ 1) {R : ℕ}
    (hl : log (2 + (R:ℝ)) ≤ 48 * (δ⁻¹)^2 * log (2 * (r:ℝ) / δ)) :
    log (2 * (R:ℝ)) ≤ 49 * (δ⁻¹)^2 * log (2 * (r:ℝ) / δ) := by
  have h₂ : 2 ≤ 2 * (r:ℝ) / δ := by
    rw [le_div_iff₀ hd]
    have : 1 ≤ (r:ℝ) := by exact_mod_cast hr
    linarith
  have h₀ : log 2 ≤ log (2 * (r:ℝ) / δ) := log_le_log (by norm_num) h₂
  have h₁ : 1 ≤ δ⁻¹ := one_le_inv₀ hd |>.mpr hd'
  have h₃ : log 2 ≤ (δ⁻¹)^2 * log (2 * (r:ℝ) / δ) :=
    h₀.trans (le_mul_of_one_le_left ((log_nonneg (by norm_num : (1:ℝ) ≤ 2)).trans h₀)
      (one_le_pow₀ h₁))
  by_cases hz : R = 0
  · rw [hz,Nat.cast_zero,mul_zero,log_zero]
    exact mul_nonneg (by positivity) (log_nonneg (by linarith))
  have hm : log (2 * (R:ℝ)) ≤ log (2 * (2 + (R:ℝ))) := log_le_log
    (by positivity) (by linarith)
  rw [log_mul (x := 2) (y := 2 + (R:ℝ)) (by norm_num) (by positivity)] at hm
  linarith only [hm,hl,h₃]

lemma full_popular_rank (f : G → Bool) (A B : Finset G)
    (hd : 0 < δ) (hd' : δ ≤ 1)
    (hc : ∀ z, δ * (Fintype.card G:ℝ) ≤ ((representations A B z).card:ℝ)) :
    log (2 * ((productMatrix f).rank:ℝ)) ≤
      49 * (δ⁻¹)^2 * log (2 * (rankOn (productMatrix f) A B:ℝ) / δ) := by
  have hrep : 0 < (representations A B 1).card := Nat.cast_pos.mp
    (lt_of_lt_of_le (by positivity) (hc 1))
  obtain ⟨p,hp⟩ := card_pos.mp hrep
  obtain ⟨⟨ha,hb⟩,_⟩ := mem_representations.mp hp
  have hr := sign_rank_pos f ⟨_,ha⟩ ⟨_,hb⟩
  exact log_rank_budget hr hd hd' (product_rank (fun g => sign (f g)) A B hr hd hd' le_rfl hc)

theorem full_popular_protocol (f : G → Bool) (A B : Finset G)
    (hd : 0 < δ) (hd' : δ ≤ 1)
    (hc : ∀ z, δ * (Fintype.card G:ℝ) ≤ ((representations A B z).card:ℝ))
    {C α : ℝ} (hC : 0 ≤ C) (hα : 0 ≤ α)
    (hf : ∃ n : ℕ, Protocol (fun x y => f (x*y)) n ∧
      (n:ℝ) ≤ exp (C * log (2 * ((productMatrix f).rank:ℝ)) ^ α)) :
    ∃ n : ℕ, Protocol (fun x : A => fun y : B => f (x.val*y.val)) n ∧
      (n:ℝ) ≤ exp (C * (49 * (δ⁻¹)^2 * log
        (2 * (rankOn (productMatrix f) A B:ℝ) / δ)) ^ α) := by
  obtain ⟨n,hp,hn⟩ := hf
  refine ⟨n,hp.precomp (fun x : A => x.val) (fun y : B => y.val),hn.trans ?_⟩
  have h := sign_rank_pos f univ_nonempty univ_nonempty
  rw [rankOn_univ] at h
  have h' : 1 ≤ ((productMatrix f).rank:ℝ) := by exact_mod_cast h
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (log_nonneg (by linarith)) (full_popular_rank f A B hd hd' hc) hα) hC)

variable [Group.IsSolvable G]

theorem full_popular_solvable (f : G → Bool) (A B : Finset G)
    (hd : 0 < δ) (hd' : δ ≤ 1)
    (hc : ∀ z, δ * (Fintype.card G:ℝ) ≤ ((representations A B z).card:ℝ)) :
    ∃ n : ℕ, Protocol (fun x : A => fun y : B => f (x.val*y.val)) n ∧
      (n:ℝ) ≤ exp (10^15 * (49 * (δ⁻¹)^2 * log
        (2 * (rankOn (productMatrix f) A B:ℝ) / δ)) ^ (3/4:ℝ)) :=
  full_popular_protocol f A B hd hd' hc (by positivity) (by positivity)
    (solvable_stretched G f)

theorem full_popular_twoThirds (hi : TwoThirds.Inverse) (f : G → Bool) (A B : Finset G)
    (hd : 0 < δ) (hd' : δ ≤ 1)
    (hc : ∀ z, δ * (Fintype.card G:ℝ) ≤ ((representations A B z).card:ℝ)) :
    ∃ n : ℕ, Protocol (fun x : A => fun y : B => f (x.val*y.val)) n ∧
      (n:ℝ) ≤ exp (10^17 * (49 * (δ⁻¹)^2 * log
        (2 * (rankOn (productMatrix f) A B:ℝ) / δ)) ^ (2/3:ℝ)) :=
  full_popular_protocol f A B hd hd' hc (by positivity) (by positivity)
    (TwoThirds.solvable hi G f)

end LogRank.Fractional
