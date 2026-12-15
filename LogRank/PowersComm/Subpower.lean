module

public import LogRank.PowersComm.Hereditary

/-!
# Uniformly small relative tensor spans give subpower communication
-/

@[expose] public section
noncomputable section
namespace LogRank.Powers
open Entropy Entropy.Law PowersRank PowersPeel Fractional Matrix Finset Real
open scoped Classical Matrix

variable {X Y : Type} {g : Bool → ℝ} {f : X → Y → Bool}
  {M : Matrix X Y ℝ} {S : Finset X} {T : Finset Y}
  {m R s b : ℕ} {U V L A B C : ℝ}

lemma linear_step (hm : 2 ≤ m) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hs : 2 ≤ s) (hsR : s ≤ R) (hl : 16 ≤ log (s:ℝ))
    (hv : max 1000 (128*height m) / t ≤ log (s:ℝ)) :
    ∃ U, Admissible s m U ∧ exp U ≤ exp (t*log (R:ℝ)) ∧
      allowance s m U <
        m*log (s:ℝ) - log (exp (-(10^6 * m * height m / t^2 + 1)) * (s:ℝ)^m) := by
  have hp : 0 < log (s:ℝ) := by linarith only [hl]
  have h₀ : 0 < (s:ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_iff₀ ht,mul_comm _ t] at hv
  obtain ⟨hu,hu'⟩ := max_le_iff.mp hv
  refine ⟨t*log (s:ℝ),⟨rank_large hs hl,hu,mul_le_of_le_one_left hp.le ht',hm,?_⟩,?_,?_⟩
  · linarith only [hu',log_height (show 1 ≤ m by omega)]
  · exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (log_le_log h₀ (Nat.cast_le.mpr hsR)) ht.le)
  rw [allowance_linear ht hp,log_mul (exp_pos _).ne' (by positivity),log_exp,log_pow]
  linarith

lemma subpower_absorb {t α : ℝ} (ht : 0 < t) (hα : 2*t ≤ α) (hr : 2 ≤ R) (C : ℝ) :
    exp (C+1) + 10^5 * exp (t*log (R:ℝ)) * height R^2 ≤
      (exp (C+1) + 10^5 * (4/t)^2) * (R:ℝ)^α := by
  have hr' : 1 ≤ (R:ℝ) := Nat.one_le_cast.mpr (by omega)
  have hl := log_nonneg hr'
  have hv : height R ≤ (4/t)*exp (t*log (R:ℝ)/2) := by
    refine (height_le_double hr).trans ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ ht]
    linarith only [add_one_le_exp (t*log (R:ℝ)/2)]
  have hv' := pow_le_pow_left₀ (show 0 ≤ height R by linarith only [height_one hr]) hv 2
  rw [mul_pow,← exp_nat_mul] at hv'
  norm_num only [Nat.cast_ofNat,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hv'
  rw [add_mul,rpow_def_of_pos (zero_lt_one.trans_le hr')]
  refine add_le_add (le_mul_of_one_le_right (exp_pos _).le (one_le_exp
    (mul_nonneg hl (by linarith only [ht,hα])))) ?_
  refine (mul_le_mul_of_nonneg_left hv' (by positivity)).trans ?_
  rw [mul_mul_mul_comm,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (by linarith only [mul_le_mul_of_nonneg_left hα hl])) (by positivity)

theorem hereditary_subpower (red : RankReduction) (hd : Direct) (it : Iterate) :
    HereditarySubpower := by
  intro m hm α hα
  let t := min 1 (α/2)
  have ht : 0 < t := lt_min (by norm_num) (by positivity)
  have ht' : t ≤ 1 := min_le_left _ _
  have ht'' : 2*t ≤ α := by linarith only [show t ≤ α/2 from min_le_right _ _]
  refine ⟨exp (-(10^6 * m * height m / t^2 + 1)),exp_pos _,?_⟩
  intro s₀
  let c := max (s₀:ℝ) (max 16 (max 1000 (128*height m) / t))
  have hc : (s₀:ℝ) ≤ c := le_max_left _ _
  refine ⟨exp (c+1) + 10^5 * (4/t)^2,by positivity,?_⟩
  intro X Y _ _ g hi hg f M R hr hh
  have hp : 1 ≤ (R:ℝ) := Nat.one_le_cast.mpr (by omega)
  have he : 1 ≤ exp (t*log (R:ℝ)) := one_le_exp (mul_nonneg ht.le (log_nonneg hp))
  obtain ⟨n,hn,hb⟩ := hereditary_run red hd it hi hg hr hh hc he
    (fun _ hs hsR hv => by
      have hv' := max_le_iff.mp (max_le_iff.mp hv.le).2
      exact linear_step hm ht ht' hs hsR hv'.1 hv'.2)
  exact ⟨n,hn,hb.trans (subpower_absorb ht ht'' hr c)⟩

end LogRank.Powers
