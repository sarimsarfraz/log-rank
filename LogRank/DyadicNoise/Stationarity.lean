module
public import LogRank.DyadicNoise.Derivative

/-! All terms in the variational derivative, and the stationarity identity for every translation. -/
@[expose] public section
noncomputable section
namespace LogRank.Dyadic
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [Fintype G] [AddCommGroup G]

variable {p w : Law G} {N T : ℕ} {ε : ℝ}

/-- Dissipation for one letter after averaging the dyadic velocities. -/
def diss (w : Law G) (N : ℕ) (a b : G) :=
  (∑ i ∈ range N, (2 : ℝ) ^ i * decay (w.walk (2^i)) a b) / (N : ℝ)

lemma E_diss (μ w : Law G) (N : ℕ) (b : G) :
    μ.E (fun a => diss w N a b) =
      (∑ i ∈ range N, (2 : ℝ) ^ i * μ.E (fun a => decay (w.walk (2^i)) a b)) / (N : ℝ) := by
  simp only [E, diss, ← mul_div_assoc, ← sum_div, mul_sum]
  rw [sum_comm]
  refine congrArg (· / (N : ℝ)) (sum_congr rfl fun i _ => sum_congr rfl fun a _ => ?_)
  ring

lemma deriv_avg (hw : ∀ x, 0 < w x) (N : ℕ) (a b : G) :
    HasDerivAt (fun t => Raw.avg (path w b t) N a) (-diss w N a b) 0 := by
  have h := HasDerivAt.fun_sum (u := range N)
    (A := fun i t => Raw.cost (Raw.walk (path w b t) (2^i)) a)
    (fun i _ => (walk_motion w b _).cost (dyadic_pos hw i) a)
  simpa only [Raw.avg, diss, Nat.cast_pow, Nat.cast_ofNat, sum_neg_distrib, neg_div] using
    h.div_const (N : ℝ)

lemma deriv_total (hw : ∀ x, 0 < w x) (p : Law G) (N : ℕ) (b : G) :
    HasDerivAt (fun t => Raw.total p (path w b t) N)
      (-(Z p w N * (tilt p w N).E (fun a => diss w N a b))) 0 := by
  have h := HasDerivAt.fun_sum (u := univ)
    (A := fun a t => p a * exp (Raw.avg (path w b t) N a))
    (fun a _ => (deriv_avg hw N a b).exp.const_mul (p a))
  convert h using 1
  · rfl
  simp only [path_zero, Raw.avg_law, E, tilt_apply, mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun a _ => ?_
  have hz := Z_pos p w N
  field_simp

lemma deriv_logZ (hw : ∀ x, 0 < w x) (p : Law G) (N : ℕ) (b : G) :
    HasDerivAt (fun t => log (Raw.total p (path w b t) N))
      (-(tilt p w N).E (fun a => diss w N a b)) 0 := by
  have he : Raw.total p (path w b 0) N = Z p w N := by rw [path_zero, Raw.total_law]
  have h := (deriv_total hw p N b).log (show Raw.total p (path w b 0) N ≠ 0 by
    rw [he]; exact (Z_pos _ _ _).ne')
  simpa only [he, neg_div, mul_div_cancel_left₀ _ (Z_pos p w N).ne'] using h

lemma deriv_charge (hw : ∀ x, 0 < w x) (N : ℕ) (ht : 1 ≤ T) (ε : ℝ) (b : G) :
    HasDerivAt (fun t => Raw.charge (path w b t) N T ε)
      (ε * (topTime N : ℝ) / 2 *
        (D (w.walk (topTime N)) b + D ((w.walk (topTime N)).walk T) b)) 0 := by
  have h₁ := (walk_motion w b _).ent (walk_pos hw (topTime_pos N))
  have h₂ := (walk_motion w b _).ent (walk_pos hw (Nat.mul_pos ht (topTime_pos N)))
  convert (h₁.const_mul (ε / 2)).add (h₂.const_mul (ε / (2 * T))) using 1
  · rfl
  rw [walk_walk, Nat.cast_mul]
  field_simp

theorem Minimum.stationary (h : Minimum p w N T ε) (ht : 1 ≤ T) : Stationary p w N T ε := by
  intro b
  have hd := (deriv_logZ h.pos p N b).add (deriv_charge h.pos N ht ε b)
  have he := (h.local b).hasDerivAt_eq_zero hd
  rw [← E_diss]
  exact (neg_add_eq_zero.mp he)

end LogRank.Dyadic
