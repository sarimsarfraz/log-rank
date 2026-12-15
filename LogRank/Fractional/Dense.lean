module
public import LogRank.Fractional.Domain.Bounds
public import LogRank.Fractional.Protocol

/-!
# Polynomial sign completion on popular product sets

Every element of AB must have at least δ|G| representations. Neither
the group nor the input sets need be commutative. The prescribed
function may be represented by any total function agreeing with it
on AB.
-/
@[expose] public section
noncomputable section
namespace LogRank.Fractional
open Finset Real
open scoped Classical

variable {G : Type} [Group G] [Fintype G] {A B : Finset G} {δ : ℝ}

lemma popular_ambient (ha : A.Nonempty) (hb : B.Nonempty) (hd : 0 < δ)
    (hp : ∀ a ∈ A, ∀ b ∈ B, δ * (Fintype.card G:ℝ) ≤ ((representations A B (a*b)).card:ℝ)) :
    Popular A B (Fintype.card G) δ := by
  refine ⟨ha,hb,Nat.cast_le.mpr (card_le_univ _),Nat.cast_le.mpr (card_le_univ _),hd,?_⟩
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_productSet.mp hz
  exact hp x hx y hy

theorem dense_completion (f : G → Bool) (ha : A.Nonempty) (hb : B.Nonempty) (hd : 0 < δ)
    (hp : ∀ a ∈ A, ∀ b ∈ B, δ * (Fintype.card G:ℝ) ≤ ((representations A B (a*b)).card:ℝ)) :
    ∃ F : G → Bool, (∀ a ∈ A, ∀ b ∈ B, F (a*b) = f (a*b)) ∧
      log (2 * ((productMatrix F).rank:ℝ)) ≤
        10^9 * (δ⁻¹)^8 * log (2 * (rankOn (productMatrix f) A B:ℝ) / δ) := by
  have h := popular_ambient ha hb hd hp
  have hr := sign_rank_pos f ha hb
  obtain ⟨F,hF,hR⟩ := dense_completion_bound f h hr le_rfl
  refine ⟨F,fun a hx b hy => hF _ (mul_mem_productSet hx hy),?_⟩
  have ht := sign_rank_pos F univ_nonempty univ_nonempty
  rw [rankOn_univ] at ht
  refine (log_le_log (by positivity) ?_).trans (Bounds.dense_log hr hd h.one)
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hR) (by norm_num)

theorem dense_rank_polynomial (f : G → Bool) (ha : A.Nonempty) (hb : B.Nonempty) (hd : 0 < δ)
    (hp : ∀ a ∈ A, ∀ b ∈ B, δ * (Fintype.card G:ℝ) ≤ ((representations A B (a*b)).card:ℝ)) :
    ∃ F : G → Bool, (∀ a ∈ A, ∀ b ∈ B, F (a*b) = f (a*b)) ∧
      2 * ((productMatrix F).rank:ℝ) ≤
        (2 * (rankOn (productMatrix f) A B:ℝ) / δ) ^ (10^9 * (δ⁻¹)^8) := by
  obtain ⟨F,hF,hR⟩ := dense_completion f ha hb hd hp
  have hr := sign_rank_pos f ha hb
  have ht := sign_rank_pos F univ_nonempty univ_nonempty
  rw [rankOn_univ] at ht
  refine ⟨F,hF,?_⟩
  rw [rpow_def_of_pos (by positivity),mul_comm (log _)]
  exact (log_le_iff_le_exp (by positivity)).mp hR

theorem dense_protocol (f : G → Bool) (ha : A.Nonempty) (hb : B.Nonempty) (hd : 0 < δ)
    (hp : ∀ a ∈ A, ∀ b ∈ B, δ * (Fintype.card G:ℝ) ≤ ((representations A B (a*b)).card:ℝ))
    {C β : ℝ} (hC : 0 ≤ C) (hβ : 0 ≤ β)
    (hf : ∀ F : G → Bool, ∃ n : ℕ, Protocol (fun x y => F (x*y)) n ∧
      (n:ℝ) ≤ exp (C * log (2 * ((productMatrix F).rank:ℝ)) ^ β)) :
    ∃ n : ℕ, Protocol (fun x : A => fun y : B => f (x.val*y.val)) n ∧
      (n:ℝ) ≤ exp (C * (10^9 * (δ⁻¹)^8 * log
        (2 * (rankOn (productMatrix f) A B:ℝ) / δ)) ^ β) := by
  obtain ⟨F,hF,hR⟩ := dense_completion f ha hb hd hp
  obtain ⟨n,hp,hn⟩ := hf F
  have he (x : A) (y : B) := hF _ x.property _ y.property
  refine ⟨n,?_,hn.trans ?_⟩
  · simpa only [he] using hp.precomp (fun x : A => x.val) (fun y : B => y.val)
  have ht := sign_rank_pos F univ_nonempty univ_nonempty
  rw [rankOn_univ] at ht
  have hr : 1 ≤ ((productMatrix F).rank:ℝ) := Nat.one_le_cast.mpr ht
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (log_nonneg (by linarith)) hR hβ) hC)

end LogRank.Fractional
