module

public import LogRank.PowersRegular.Spec

/-!
# Tilting and the equality case of the finite log-sum inequality
-/

@[expose] public section
noncomputable section
namespace LogRank.PowersRegular
open Entropy Entropy.Law PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X : Type} [Fintype X] {p q : Law X}

theorem eq_of_KL_nonpos (ha : p.AC q) (hle : p.KL q ≤ 0) : p = q := by
  ext x
  by_contra hn
  have hs : p x * (log (q x) - log (p x)) < q x - p x := by
    rcases (p.nn x).eq_or_lt with he|hp
    · rw [← he] at hn ⊢
      simpa using lt_of_le_of_ne (q.nn x) hn
    have hq := ha x hp
    have h := log_lt_sub_one_of_pos (div_pos hq hp)
      (fun he => hn ((div_eq_one_iff_eq hp.ne').mp he).symm)
    rw [log_div hq.ne' hp.ne'] at h
    refine (mul_lt_mul_of_pos_left h hp).trans_eq ?_
    field_simp
  have h : p.E (fun i => log (q i) - log (p i)) < ∑ i, (q i - p i) :=
    sum_lt_sum (fun i _ => log_ratio _ _ (p.nn i) (q.nn i) (ha i)) ⟨x,mem_univ _,hs⟩
  rw [sum_sub_distrib,p.total,q.total,E_sub] at h
  rw [KL,E_sub] at hle
  linarith only [h,hle]

variable (p) (f : X → ℝ)

def Z := p.E fun x => exp (f x)

theorem Zpos : 0 < Z p f := by
  obtain ⟨x,hx⟩ := p.exists_pos
  exact sum_pos' (fun i _ => mul_nonneg (p.nn i) (exp_pos _).le)
    ⟨x,mem_univ _,mul_pos hx (exp_pos _)⟩

def tilt : Law X where
  mass x := p x * exp (f x) / Z p f
  nn x := div_nonneg (mul_nonneg (p.nn x) (exp_pos _).le) (Zpos _ _).le
  total := by rw [← sum_div]; exact div_self (Zpos p f).ne'

theorem tilt_pos (x : X) : 0 < tilt p f x ↔ 0 < p x := by
  change 0 < p x * exp (f x) / Z p f ↔ _
  rw [lt_div_iff₀ (Zpos _ _),zero_mul,mul_pos_iff_of_pos_right (exp_pos _)]

theorem tilt_AC : (tilt p f).AC p := fun x => (tilt_pos p f x).mp

theorem AC_tilt : p.AC (tilt p f) := fun x => (tilt_pos p f x).mpr

theorem log_tilt (x : X) (hx : 0 < p x) :
    log (tilt p f x) = log (p x) + f x - log (Z p f) := by
  change log (p x * exp (f x) / Z p f) = _
  rw [log_div (mul_pos hx (exp_pos _)).ne' (Zpos _ _).ne',log_mul hx.ne' (exp_pos _).ne',log_exp]

theorem KL_tilt (ha : q.AC p) :
    q.KL (tilt p f) = q.KL p - q.E f + log (Z p f) := by
  rw [KL,KL,← E_sub,← E_const q (log _),← E_add]
  refine q.E_congr fun x hx => ?_
  rw [log_tilt _ _ _ (ha x hx)]
  ring

theorem tilt_KL :
    (tilt p f).KL p = (tilt p f).E f - log (Z p f) := by
  have hh := KL_tilt p f (tilt_AC p f)
  have hz : (tilt p f).KL (tilt p f) = 0 := by simp only [KL,sub_self,E_const]
  linarith only [hh,hz]

end LogRank.PowersRegular
