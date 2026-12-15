module

public import LogRank.GroupEntropy.Products

/-!
# Predicting one noisy factor from a common product

Given two input-dependent noisy laws P,Q and their priors U,V, suppose
the observer knows only M = P * Q. Reweight the prior on triples a,b,c
by the likelihood ratio M(c)/(U*V)(c), then predict a. A finite log-sum
bound makes the forecast cost telescope in the number of factors.
-/

@[expose] public section
noncomputable section

namespace LogRank.GroupEntropy

open Entropy Entropy.Law Finset Real
open scoped Classical

variable {A : Type} [Fintype A]

/-- Relative entropy against a subprobability forecast. -/
def risk (p : Law A) (b : A → ℝ) : ℝ := p.E fun a => log (p a) - log (b a)

variable [Fusion A] (U V M : Law A)

def ratio (c : A) : ℝ := M c / (U*V) c

theorem ratio_nn (c : A) : 0 ≤ ratio U V M c := div_nonneg (M.nn c) ((U*V).nn c)

def forecast (a : A) : ℝ :=
  U a * V.E (fun b => (Fusion.kernel a b).E (ratio U V M))

theorem forecast_nn (a : A) : 0 ≤ forecast U V M a :=
  mul_nonneg (U.nn a) (V.E_nonneg fun _ => E_nonneg _ (ratio_nn U V M))

theorem forecast_total : ∑ a, forecast U V M a ≤ 1 := by
  change U.E (fun a => V.E (fun b => (Fusion.kernel a b).E (ratio U V M))) ≤ 1
  rw [← E_mul _ _ (ratio U V M)]
  refine le_trans ?_ M.total.le
  refine sum_le_sum fun c _ => ?_
  rcases ((U*V).nn c).eq_or_lt with h|h
  · rw [← h,zero_mul]
    exact M.nn c
  exact (mul_div_cancel₀ _ h.ne').le

variable {U V} {P Q : Law A}

/-- Pointwise cost and positivity on the actual support. -/
theorem forecast_one (hP : P.AC U) (hQ : Q.AC V) {a : A} (ha : 0 < P a) :
    0 < forecast U V (P*Q) a ∧
    log (P a) - log (forecast U V (P*Q) a) ≤
    log (P a) - log (U a) + Q.KL V -
      Q.E (fun b => (Fusion.kernel a b).E
        fun c => log ((P*Q) c) - log ((U*V) c)) := by
  let R := Q.joint (Fusion.kernel a)
  let r := fun z : A × A => V z.1 * Fusion.kernel a z.1 z.2 * ratio U V (P*Q) z.2
  have hr (z : A × A) : 0 ≤ r z :=
    mul_nonneg (mul_nonneg (V.nn _) ((Fusion.kernel a _).nn _)) (ratio_nn _ _ _ _)
  have hrp (z : A × A) (hz : 0 < R z) : 0 < r z := by
    have hb := pos_of_mul_pos_left hz ((Fusion.kernel a z.1).nn z.2)
    have hc := pos_of_mul_pos_right hz (Q.nn z.1)
    exact mul_pos (mul_pos (hQ _ hb) hc) (div_pos (mul_atom_pos ha hb _ hc)
      (mul_atom_pos (hP _ ha) (hQ _ hb) _ hc))
  have hpos : 0 < ∑ z, r z := by
    obtain ⟨z,hz⟩ := R.exists_pos
    exact (hrp z hz).trans_le (single_le_sum (f := r) (fun y _ => hr y) (mem_univ _))
  have he : forecast U V (P*Q) a = U a * ∑ z, r z := by
    rw [forecast,Fintype.sum_prod_type]
    simp only [r,E,mul_sum,mul_assoc]
  rw [he]
  refine ⟨mul_pos (hP _ ha) hpos,?_⟩
  have he' : R.E (fun z => log (r z) - log (R z)) =
      Q.E (fun b => (Fusion.kernel a b).E
        (fun c => log ((P*Q) c) - log ((U*V) c))) - Q.KL V := by
    rw [show R = _ from (rfl : R = Q.joint (Fusion.kernel a)),E_joint,KL,← E_sub]
    refine Q.E_congr fun b hb => ?_
    rw [← (Fusion.kernel a b).E_const (log (Q b) - log (V b)),← E_sub]
    refine E_congr _ fun c hc => ?_
    have hm := mul_atom_pos ha hb c hc
    have hu := mul_atom_pos (hP _ ha) (hQ _ hb) c hc
    dsimp only [r,R,ratio,joint_apply]
    rw [log_mul (mul_pos (hQ _ hb) hc).ne' (div_pos hm hu).ne',
      log_mul (hQ _ hb).ne' hc.ne',log_mul hb.ne' hc.ne',log_div hm.ne' hu.ne']
    ring
  have h := R.log_sum r hr hrp
  rw [he'] at h
  rw [log_mul (hP _ ha).ne' hpos.ne']
  linarith

theorem forecast_pos (hP : P.AC U) (hQ : Q.AC V) {a : A} (ha : 0 < P a) :
    0 < forecast U V (P*Q) a := (forecast_one hP hQ ha).1

theorem forecast_bound (hP : P.AC U) (hQ : Q.AC V) :
    risk P (forecast U V (P*Q)) ≤ P.KL U + Q.KL V - (P*Q).KL (U*V) := by
  calc
    _ ≤ P.E (fun a => log (P a) - log (U a) + Q.KL V -
          Q.E (fun b => (Fusion.kernel a b).E
            fun c => log ((P*Q) c) - log ((U*V) c))) :=
      P.E_mono fun _ ha => (forecast_one hP hQ ha).2
    _ = _ := by simp only [KL,E_mul,E_sub,E_add,E_const]

end LogRank.GroupEntropy
