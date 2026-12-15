module
public import LogRank.ParkMany.Fiber
public import LogRank.DyadicRestrict.Spec

/-! Choosing the number of padded observations within the terminal walk budget. -/
@[expose] public section
noncomputable section
namespace LogRank.Park.Many
open Entropy Entropy.Law Finset Real
open scoped Classical

open Heat Marton LogRank.Dyadic

variable {G : Type} [AddCommGroup G] [Fintype G]

variable {w p : Law G} {N T n : ℕ} {L : ℝ}

theorem padded_length (hL : 1000 ≤ L) (hn : 1 ≤ n) (hu : (n:ℝ) ≤ L)
    (ht : L^16 ≤ (T:ℝ)) :
    ∃ t : ℕ, 0 < t ∧ t*n ≤ T ∧ L^16 ≤ 2*(t:ℝ)*n := by
  have hp : 0 < L := by linarith
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hh : 2*(n:ℝ) ≤ L^16 := by
    refine (mul_le_mul (show 2 ≤ L by linarith) hu hn'.le hp.le).trans ?_
    rw [← sq]
    exact pow_le_pow_right₀ (by linarith) (by decide)
  let t := ⌊L^16/n⌋₊
  have h₁ : (t:ℝ) * n ≤ L^16 := (le_div_iff₀ hn').mp (Nat.floor_le (by positivity))
  have h₂ := (div_lt_iff₀ hn').mp (Nat.lt_floor_add_one (L^16/n))
  change L^16 < ((t:ℝ)+1)*n at h₂
  have h₃ : 0 < (t:ℝ)*n := by linarith
  exact ⟨t,Nat.cast_pos.mp (pos_of_mul_pos_left h₃ hn'.le),
    by exact_mod_cast h₁.trans ht,by linarith⟩

theorem from_regular (hr : Regular p w N T L) (hb : ∀ x : G, x+x=0)
    (hL : 1000 ≤ L) (hn : 1 ≤ n) (hu : (n:ℝ) ≤ L)
    (ht : L^16 ≤ (T:ℝ)) (he : ((w.walk (topTime N)).walk T).H ≤ L^29) :
    Loss w N n (5/L^11) (5*n/L^16) := by
  obtain ⟨t,ht₁,ht₂,ht₃⟩ := padded_length hL hn hu ht
  intro i hi X
  have h₁ := Nat.mul_le_mul ht₂ (time_mono hi)
  rw [Nat.mul_assoc] at h₁
  have h (U : AddSubgroup G) := factor_estimates w h₁ U
  simp only [← walk_walk] at h
  have h₂ := two_small hb hL ((w.walk (2^i)).walk n) ht₁ ((h ⊥).1.trans he)
    (fun U hU => (h U).2.trans (hr U hU).2) X
  have hp : 0 < L := by linarith
  have hp' : 0 < (t:ℝ) := Nat.cast_pos.mpr ht₁
  have h₃ : X.H/t ≤ 2*(n:ℝ)/L^16 * X.H := by
    rw [div_le_iff₀ hp',div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left ht₃ X.H_nonneg).trans_eq (by ring)
  have h₄ : 0 ≤ X.H/t := div_nonneg X.H_nonneg hp'.le
  have h₅ : 0 ≤ 1/L^11 := by positivity
  unfold Two.loss Two.observation
  simp only [div_eq_mul_inv] at h₂ h₃ h₄ h₅ ⊢
  linarith only [h₂,h₃,h₄,h₅]

/-- The error at total zero is cubic in the arity. -/
theorem rate_bound {m a d q : ℝ} (hL : 1000 ≤ L)
    (hn : 1 ≤ n) (hu : (n:ℝ) ≤ L) (hN : 1 ≤ N) (hN' : (N:ℝ) ≤ L)
    (hd : 0 ≤ d) (ha : a ≤ d) (hq : q ≤ L^12) :
    m*d/N + n*(5/L^11) + (5*n/L^16)*n*(a+n*q) ≤
      10*(n:ℝ)^3 / L^4 + (m+1)*d/N := by
  have hp : 0 < L := by linarith
  have h₁ : 1 ≤ L := by linarith
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have ht : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have h₀ : 5*(n:ℝ)^2*N ≤ L^16 := by
    calc
      _ ≤ L*L^2*L := mul_le_mul
        (mul_le_mul (by linarith) (pow_le_pow_left₀ (Nat.cast_nonneg _) hu 2)
          (by positivity) hp.le) hN' ht.le (by positivity)
      _ = L^4 := by ring
      _ ≤ _ := pow_le_pow_right₀ h₁ (by decide)
  have hd' : (5*n/L^16)*n*a ≤ d/N := by
    refine (mul_le_mul_of_nonneg_left ha (by positivity : (0:ℝ) ≤ 5*n/L^16*n)).trans ?_
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) ht]
    exact le_trans (le_of_eq (show 5*(n:ℝ)*n*d*N = d*(5*(n:ℝ)^2*N) by ring))
      (mul_le_mul_of_nonneg_left h₀ hd)
  have hq' : (5*n/L^16)*n*(n*q) ≤ 5*(n:ℝ)^3/L^4 := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg n))
      (by positivity : (0:ℝ) ≤ 5*n/L^16*n)).trans_eq ?_
    field_simp
  have he : n*(5/L^11) ≤ 5*(n:ℝ)^3/L^4 := by
    rw [← mul_div_assoc,mul_comm (n:ℝ)]
    calc
      _ ≤ 5*(n:ℝ)^3/L^11 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_self_pow₀ hn' (by decide)) (by norm_num)) (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ h₁ (by decide))
  rw [mul_add _ a]
  simp only [div_eq_mul_inv] at hd' hq' he ⊢
  linarith only [hd',hq',he]

end LogRank.Park.Many
