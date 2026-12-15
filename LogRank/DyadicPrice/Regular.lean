module
public import LogRank.DyadicPrice.Gibbs
public import LogRank.DyadicRestrict.Spec

/-! A two-observation estimate at every dyadic time from the single terminal walk test. -/
@[expose] public section
noncomputable section
namespace LogRank.Dyadic
open Entropy Entropy.Law Finset Real
open scoped Classical
open Heat Park

variable {G : Type} [AddCommGroup G] [Fintype G]

variable {w p : Law G} {N T : ℕ} {L : ℝ}

lemma Regular.observations (hr : Regular p w N T L)
    (hb : ∀ x : G, x+x=0) (hL : 1000 ≤ L) (ht : 1 ≤ T)
    (he : ((w.walk (topTime N)).walk T).H ≤ L^29) (X : Law G)
    {i : ℕ} (hi : i < N) :
    Two.loss X (w.walk (2^i)) ≤ 32/15 * (2/L^11 + X.H/T) := by
  have h (U : AddSubgroup G) := factor_estimates w
    (Nat.mul_le_mul_left T (time_mono hi)) U
  simp only [← walk_walk] at h
  refine two_small hb hL _ ht ((h ⊥).1.trans he) (fun U hu => ?_) X
  exact (h U).2.trans (hr U hu).2

lemma Regular.split_loss (hr : Regular p w N T L)
    (hb : ∀ x : G, x+x=0) (hw : ∀ x, 0 < w x) (hn : 1 ≤ N)
    (hL : 1000 ≤ L) (ht : 1 ≤ T)
    (he : ((w.walk (topTime N)).walk T).H ≤ L^29) (h : G) :
    log (splitMass w N h) ≤ D w h / N +
      32/15 * (2/L^11 + (splitLaw w N h).H/T) := by
  rw [split_identity]
  refine (split_price hb hw hn _ _).trans (add_le_add le_rfl ?_)
  rw [div_le_iff₀ (show 0 < (N:ℝ) by exact_mod_cast hn),mul_comm _ (N:ℝ)]
  refine (sum_le_sum (s := range N) (fun i hi =>
    hr.observations hb hL ht he (splitLaw w N h) (mem_range.mp hi))).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul]

end LogRank.Dyadic
