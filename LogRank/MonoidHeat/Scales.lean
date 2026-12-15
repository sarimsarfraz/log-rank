module
public import LogRank.MonoidHeat.Reference

/-!
# Averaging the two divergence drops

Dilate the finite dyadic grid by the ceiling of K. This puts every
sampled time in the required separation window. The fine grid gives
a further factor of 1/m when comparing mt and (m+1)t, paying for the
possibly m times larger initial divergence of a visible sum.
-/

@[expose] public section
noncomputable section
namespace LogRank.MonoidHeat
open Entropy Finset Real
open Heat (Grid WeakScale)
open scoped Classical

variable {M : Type} [Fintype M] [AddCommMonoid M]
  {T : Grid} {K d : ℝ} {m : ℕ}

def time (T : Grid) (K : ℝ) (u : T.Index) := T.time u * ⌈K⌉₊

lemma time_window (h : T.Good K) (u : T.Index) :
    K ≤ (time T K u:ℝ) ∧ (time T K u:ℝ) ≤ K^3 := by
  have hk := zero_lt_one.trans_le h.one
  have hh : 2 ≤ K := by linarith only [h.large,log_le_sub_one_of_pos hk]
  have ht : (T.time u:ℝ) ≤ K :=
    (h.time_upper u).trans ((rpow_le_rpow_of_exponent_le h.one
      (by norm_num : (2/5:ℝ) ≤ 1)).trans_eq (rpow_one _))
  have hc : (⌈K⌉₊:ℝ) ≤ K^2 := by
    nlinarith only [Nat.ceil_lt_add_one hk.le,hh]
  rw [time,Nat.cast_mul]
  exact ⟨(Nat.le_ceil K).trans (le_mul_of_one_le_left (Nat.cast_nonneg _)
    (Nat.one_le_cast.mpr (T.time_pos u))),
    (mul_le_mul ht hc (Nat.cast_nonneg _) hk.le).trans_eq (by ring)⟩

variable (η : Law M) {ν : Law M} {a : M} {b : ℝ}

lemma coarse (T : Grid) (K : ℝ) (hm : 1 ≤ m) (ha : exp (-b) ≤ ν a) :
    T.law.E (fun u => D η ν a (time T K u) - D η ν a (m * time T K u)) ≤
      (Nat.clog 2 m:ℝ)/T.L * b := by
  have hp := (exp_pos _).trans_le ha
  let f (t : ℕ) := D η ν a (t * ⌈K⌉₊)
  have h := T.dilate f (fun t _ => D_nn η hp _)
    (fun t u _ htu => D_anti η hp (Nat.mul_le_mul_right _ htu)) hm
    (Nat.le_pow_clog (by decide) _)
  simp only [f,Nat.mul_assoc,time] at h ⊢
  exact h.trans (mul_le_mul_of_nonneg_left (D_bound η ha _) (by positivity))

lemma fine (T : Grid) (K : ℝ) (hm : 1 ≤ m) (hm' : m ≤ T.A) (ha : exp (-b) ≤ ν a) :
    T.law.E (fun u => D η ν a (m * time T K u) - D η ν a (m * time T K u + time T K u)) ≤
      3 / ((m:ℝ)*T.L) * b := by
  have hp := (exp_pos _).trans_le ha
  let f (t : ℕ) := D η ν a (t * ⌈K⌉₊)
  have h := T.fine f (fun t _ => D_nn η hp _)
    (fun t u _ htu => D_anti η hp (Nat.mul_le_mul_right _ htu)) hm hm'
  simp only [f,Nat.mul_assoc,time,Nat.succ_mul,Nat.add_mul] at h ⊢
  exact h.trans (mul_le_mul_of_nonneg_left (D_bound η ha _) (by positivity))

lemma average_price (hs : WeakScale K d m) (h : T.Good K) :
    (Nat.clog 2 m:ℝ)/T.L * (3*d*log K) + 3/((m:ℝ)*T.L) * (3*m*d*log K) + 7 ≤
      1000 * d * log (2 * (m:ℝ)) := by
  have hm : 0 < (m:ℝ) := zero_lt_one.trans_le hs.count_real
  have hl : 0 < (T.L:ℝ) := Nat.cast_pos.mpr T.hL
  have hd := hs.d_pos
  have hp := hs.log_pos
  have h₁ : (Nat.clog 2 m:ℝ)/T.L * (3*d*log K) ≤ 18 * d * log (2 * (m:ℝ)) := by
    refine (mul_le_mul_of_nonneg_right (h.cost hs.count) (by positivity : 0 ≤ 3*d*log K)).trans_eq ?_
    field_simp
    ring
  have h₂ : 3/((m:ℝ)*T.L) * (3*m*d*log K) ≤ 54 * d := by
    calc
      _ ≤ 3/((m:ℝ)*T.L) * (3*m*d*(6*T.L)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h.scales_lower (by positivity))
          (by positivity)
      _ = _ := by field_simp; ring
  linarith [mul_le_mul_of_nonneg_left hs.half hd.le,hs.degree]


theorem averaged {Ω : Type} [Fintype Ω] (ρ : Law Ω) (A U : Ω → M)
    (h : WeakScale K d m)
    (ha : ∀ x, 0 < ρ x → exp (-(3*d*log K)) ≤ ν (A x))
    (hu : ∀ x, 0 < ρ x → exp (-(3*m*d*log K)) ≤ ν (U x))
    {Z : ℝ} (hz : ∀ t : ℕ, K ≤ (t:ℝ) → (t:ℝ) ≤ K^3 →
      Z ≤ ρ.E (fun x => D η ν (A x) t - D η ν (A x) (m*t)) +
        ρ.E (fun x => D η ν (U x) (m*t) - D η ν (U x) (m*t+t)) + 7) :
    Z ≤ 1000 * d * log (2 * (m:ℝ)) := by
  obtain ⟨T,hT⟩ := Heat.good_grid h.one (by linarith only [h.large])
  have he := T.law.le_E_of_forall_le fun u _ =>
    hz (time T K u) (time_window hT u).1 (time_window hT u).2
  rw [Law.E_add,Law.E_add,Law.E_const,Law.E_comm T.law ρ,Law.E_comm T.law ρ] at he
  refine he.trans ((add_le_add (add_le_add ?_ ?_) le_rfl).trans (average_price h hT))
  · exact ρ.E_le_of_forall_le fun x hx => coarse η T K h.count (ha x hx)
  exact ρ.E_le_of_forall_le fun x hx => fine η T K h.count (h.count_le hT) (hu x hx)

end LogRank.MonoidHeat
