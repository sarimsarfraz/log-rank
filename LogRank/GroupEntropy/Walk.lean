module

public import LogRank.GroupEntropy.Denoise

/-!
# The entropy telescope for probability convolution

The information in one noisy constituent is monotone under convolution.
The information in a common noisy constituent of many independent inputs
is bounded below using joint convexity. Neither step uses cancellation.
-/

@[expose] public section
noncomputable section

namespace LogRank.GroupEntropy

open Entropy Entropy.Law Finset Real
open scoped Classical

variable {A : Type} [Fintype A] [Fusion A] (p : Law A)

/-- Information in a constituent of one label times t independent draws. -/
def gain (t : ℕ) : ℝ := p.E fun x => (atom x * p^t).KL (p * p^t)

theorem gain_nonneg (t : ℕ) : 0 ≤ gain p t :=
  p.le_E_of_forall_le fun _ hx => KL_nonneg (ac_mul_right (ac_atom hx) _)

theorem gain_le (t : ℕ) : gain p t ≤ p.H := by
  calc
    _ ≤ p.E (fun x => (atom x).KL p) :=
      p.E_mono fun _ hx => KL_mul_le (ac_atom hx) _
    _ = _ := by
      simp only [KL,atom_E,H]
      simp [E,atom]

theorem gain_anti : Antitone (gain p) := by
  intro n m h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  refine p.E_mono fun x hx => ?_
  rw [pow_add,← mul_assoc,← mul_assoc]
  exact KL_mul_le (ac_mul_right (ac_atom hx) _) _

/-- One scale has a small drop in its entropy increment. -/
theorem gain_drop {X : ℝ} (hX : 1 ≤ X) {q : ℕ} (hq : 1 ≤ q)
    (hp : p.H ≤ q * log X) (b : ℕ) (hb : 1 < b) :
    ∃ t : ℕ, 1 ≤ t ∧ (t : ℝ) ≤ X ∧ gain p t - gain p (b*t) ≤ q * log (b : ℝ) := by
  have hbr : 1 < (b : ℝ) := by exact_mod_cast hb
  obtain ⟨N,hN,hN'⟩ := exists_nat_pow_near hX hbr
  by_contra! hbad
  have hsum : (∑ _ ∈ range (N+1), (q : ℝ) * log (b : ℝ)) ≤
      ∑ j ∈ range (N+1), (gain p (b^j) - gain p (b^(j+1))) := by
    refine sum_le_sum fun j hj => ?_
    have hle : ((b^j : ℕ) : ℝ) ≤ X := by
      rw [Nat.cast_pow]
      exact (pow_le_pow_right₀ hbr.le (Nat.le_of_lt_succ (mem_range.mp hj))).trans hN
    rw [pow_succ']
    exact (hbad _ (Nat.one_le_pow _ _ (by omega)) hle).le
  rw [sum_const,card_range,nsmul_eq_mul,sum_range_sub' (fun j => gain p (b^j)),pow_zero] at hsum
  have hlog := log_lt_log (lt_of_lt_of_le zero_lt_one hX) hN'
  rw [log_pow] at hlog
  have hq' : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  linarith [mul_lt_mul_of_pos_left hlog hq',gain_nonneg p (b^(N+1)),gain_le p 1]

/-- Expected relative entropy from observing a constituent of the
product of k independent labels times an independent noise law v. -/
def spread (k : ℕ) (v : Law A) : ℝ :=
  (p.samples (Fin k)).E fun y => (product y * v).KL (p^k * v)

theorem spread_zero (v : Law A) : spread p 0 v = 0 := by
  have h (y : Fin 0 → A) : product y = 1 := by simp [product]
  simp only [spread,h,pow_zero,KL,sub_self,E_const]

/-- Split off a single input. Apply the chain rule, then forget
that input in the remaining conditional information. -/
theorem spread_step (k t : ℕ) :
    gain p (k+t) + spread p k (p^(t+1)) ≤ spread p (k+1) (p^t) := by
  let u := p.samples (Fin k)
  let v := p^t
  let L := fun x => atom x * (p^k * v)
  let K := fun x (y : Fin k → A) => atom x * (product y * v)
  have hL (x : A) : u.bind (K x) = L x := by
    dsimp only [L,K,u]
    rw [mul_comm (atom x),← bind_product_mul,bind_mul]
    exact congrArg _ (funext fun y => mul_comm _ _)
  have hK (y : Fin k → A) : p.bind (fun x => K x y) = product y * p^(t+1) := by
    dsimp only [K,v]
    rw [← mul_bind,pow_succ']
    ac_rfl
  have hK' : p.bind L = p^k * p^(t+1) := by
    dsimp only [L,v]
    rw [← mul_bind,pow_succ']
    ac_rfl
  have hchain (x : A) :
      u.E (fun y => (K x y).KL (p^(k+1)*v)) =
      (L x).KL (p * p^(k+t)) + u.E (fun y => (K x y).KL (L x)) := by
    rw [KL_chain u (K x),hL,pow_succ',pow_add,mul_assoc,add_comm]
  have hconv : spread p k (p^(t+1)) ≤ p.E (fun x => u.E (fun y => (K x y).KL (L x))) := by
    rw [E_comm p u]
    refine E_mono _ fun y hy => ?_
    rw [← hK,← hK']
    refine KL_convex p _ _ (fun x _ => ?_)
    dsimp only [K,L]
    rw [mul_comm (atom x),mul_comm (atom x)]
    exact ac_mul_right (samples_product_ac p v hy) _
  calc
    _ ≤ gain p (k+t) + p.E (fun x => u.E (fun y => (K x y).KL (L x))) :=
      add_le_add_right hconv _
    _ = p.E (fun x => u.E (fun y => (K x y).KL (p^(k+1)*v))) := by
      simp only [hchain,E_add]
      simp only [gain,pow_add,L,v]
    _ = _ := by
      rw [spread,E_samples_succ]
      simp only [product_cons,mul_assoc,K,u,v]

theorem spread_lower (k m : ℕ) {N : ℕ} (h : m+k ≤ N) :
    (k : ℝ) * gain p N ≤ spread p k (p^m) := by
  induction k generalizing m with
  | zero => simp [spread_zero]
  | succ k ih =>
    refine le_trans ?_ (spread_step p k m)
    rw [Nat.cast_succ,add_mul,one_mul,add_comm]
    exact add_le_add (gain_anti p (by omega)) (ih (m+1) (by omega))

/-- Noise duration kt for the common product of k labels. -/
def run (t k : ℕ) : ℝ := spread p k (p^(k*t))

theorem run_zero (t : ℕ) : run p t 0 = 0 := spread_zero _ _

theorem run_succ (t k : ℕ) :
    run p t (k+1) =
      p.E (fun x => (p.samples (Fin k)).E (fun y =>
        (atom x * p^t * (product y * p^(k*t))).KL
          (p * p^t * (p^k * p^(k*t))))) := by
  rw [run,spread,E_samples_succ,show (k+1)*t = t+k*t by ring,pow_add,pow_succ']
  refine p.E_congr fun x _ => E_congr _ fun y _ => ?_
  rw [product_cons,mul_mul_mul_comm (atom x),mul_mul_mul_comm p]

/-- A forecast based only on the deterministic product law. -/
theorem loss_step (t : ℕ) {S F : Finset A} (hs : ∀ x, 0 < p x → x ∈ S) (hFS : F ⊆ S)
    {δ : ℝ} {q : ℕ} (hδ : 0 ≤ δ) (hsmall : S.card * δ^q ≤ 1) (hq : 1 ≤ q)
    (hsep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → aff (atom x * p^t) (atom y * p^t) ≤ δ)
    (hbad : (∑ x ∈ S \ F, p x) * log (S.card : ℝ) ≤ 1) (k : ℕ) :
    loss p k ≤ (q : ℝ) * (gain p t + run p t k - run p t (k+1)) + q + 4 := by
  let u := p.samples (Fin k)
  let v := p^(k*t)
  let P := fun x => atom x * p^t
  let Q := fun y : Fin k → A => product y * v
  let U := p * p^t
  let V := p^k * v
  let b := fun z => forecast U V (z * (p^t * v))
  have he (x : A) (y : Fin k → A) :
      b (state x y) = forecast U V (P x * Q y) := by
    simp only [b,state,P,Q,mul_mul_mul_comm (atom x) (product y) (p^t) v]
  have hP (x : A) (hx : 0 < p x) : (P x).AC U := ac_mul_right (ac_atom hx) _
  have hQ (y : Fin k → A) (hy : 0 < u y) : (Q y).AC V := samples_product_ac p v hy
  have h := denoise P p u state b (fun _ => forecast_nn _ _ _)
    (fun _ => forecast_total _ _ _) (fun x y s hx hy hs => by
      rw [he]
      exact forecast_pos (hP x hx) (hQ y hy) hs) hs hFS hδ hsmall hq hsep hbad
  refine h.trans ?_
  gcongr
  calc
    _ ≤ p.E (fun x => u.E (fun y =>
          (P x).KL U + (Q y).KL V - (P x * Q y).KL (U*V))) := by
      refine p.E_mono fun x hx => u.E_mono fun y hy => ?_
      rw [he]
      exact forecast_bound (hP x hx) (hQ y hy)
    _ = _ := by
      rw [run_succ]
      simp only [E_sub,E_add,E_const]
      rfl

theorem loss_sum_bound (t q N : ℕ) (h : ∀ k,
    loss p k ≤ (q : ℝ) * (gain p t + run p t k - run p t (k+1)) + q + 4) :
    ∑ k ∈ range N, loss p k ≤
      (q : ℝ) * (N * gain p t - run p t N) + N * (q + 4 : ℝ) := by
  have hsum := sum_le_sum (s := range N) (fun k _ => h k)
  simp only [sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at hsum
  have ht := sum_range_sub' (run p t) N
  have hzero : run p t 0 = 0 := run_zero p t
  rw [sum_sub_distrib,hzero] at ht
  linarith [congrArg (fun x => (q : ℝ) * x) ht]

theorem loss_scale_bound (t q n : ℕ) (ht : 1 ≤ t) (hn : 1 ≤ n)
    (h : ∀ k, loss p k ≤ (q : ℝ) *
      (gain p t + run p t k - run p t (k+1)) + q + 4) :
    loss p n ≤ 2 * (q : ℝ) * (gain p t - gain p (4*n*t)) + 2 * (q + 4 : ℝ) := by
  have hN : (n : ℝ) * loss p n ≤ ∑ k ∈ range (2*n), loss p k := by
    rw [two_mul,sum_range_add]
    refine le_add_of_nonneg_of_le (sum_nonneg fun k _ => loss_nonneg p k) ?_
    simpa using sum_le_sum (s := range n) (fun k _ =>
      loss_mono p (Nat.le_add_right n k))
  have hle : 2*n*t + 2*n ≤ 4*n*t := by
    have := Nat.le_mul_of_pos_right (2*n) (show 0 < t by omega)
    rw [show 4*n*t = 2 * (2*n*t) by ring]
    omega
  have hg := spread_lower p (2*n) (2*n*t) hle
  have hsum := hN.trans (loss_sum_bound p t q (2*n) h)
  unfold run at hsum
  push_cast at hg hsum
  apply le_of_mul_le_mul_left _ (show 0 < (n : ℝ) by exact_mod_cast hn)
  linarith [mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α:=ℝ) q)]

end LogRank.GroupEntropy
