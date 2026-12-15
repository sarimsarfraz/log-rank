module
public import LogRank.ParkSamples.Growth
public import LogRank.Marton.Main

/-! Controlling the number of feedback steps via reciprocal growth. -/
@[expose] public section
noncomputable section
namespace LogRank.Park
open Entropy Entropy.Law Finset Real
open scoped Classical
open Heat Marton

variable {G : Type} [AddCommGroup G] [Fintype G]

namespace Family

variable (F : Family G)

variable {F} {d r : ℝ}

omit [Fintype G] in
lemma binary_quotient (hb : ∀ x : G, x+x=0) (V : AddSubgroup G) :
    ∀ x : G ⧸ V, x+x = 0 := by
  intro x
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective V x
  rw [← map_add,hb,map_zero]

lemma step (hb : ∀ x : G, x+x=0) (hd : 0 < d) (hr : 0 ≤ r) (hsmall : 2^21*r ≤ d^2)
    (hh : 0 < F.h) (he : d*F.h ≤ F.e) (hs : F.Sparse r) :
    ∃ (U : AddSubgroup G) (P : Family (G ⧸ U)),
      0 < P.h ∧ (d+d^2/73)*P.h ≤ P.e ∧ P.Sparse (4*r) := by
  obtain ⟨U,hu,ht,hs',hv⟩ :=
    regularize (d := F.e/F.h) (div_mul_cancel₀ _ hh.ne').symm hh hs
  have hg := binary_quotient hb U
  have hq := (mul_le_mul_of_nonneg_right ((le_div_iff₀ hh).mpr he) hu.le).trans ht
  exact ⟨U,growth hg (Marton.project hg) hd hr hsmall hu hq hs' hv⟩

lemma next_bound {t : ℝ} (hd : 0 < d) (h₁ : d ≤ 1)
    (ht : t*(d+d^2/73) ≤ 74*(1-(d+d^2/73))) :
    (t+1)*d ≤ 74*(1-d) := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 73+d)
  linarith only [ht,mul_le_mul_of_nonneg_left h₁ hd.le]

/-- A sequence of n ratio increases uses at most 74(1/d − 1) steps. -/
theorem duration (hb : ∀ x : G, x+x=0) (hd : 0 < d) (hr : 0 ≤ r)
    (n : ℕ) (hsmall : 2^19*r*4^n ≤ d^2)
    (hh : 0 < F.h) (he : d*F.h ≤ F.e) (hs : F.Sparse r) :
    n * d ≤ 74 * (1-d) := by
  have h₁ : d ≤ 1 := le_of_mul_le_mul_right (by rw [one_mul]; exact he.trans F.e_le) hh
  induction n generalizing G d r with
  | zero => simp only [Nat.cast_zero,zero_mul]; linarith only [h₁]
  | succ n ih =>
    have hr' : 2^21*r ≤ d^2 := by
      have hv : (1:ℝ) ≤ 4^n := one_le_pow₀ (by norm_num)
      rw [pow_succ (4:ℝ) n] at hsmall
      linarith only [hsmall,mul_le_mul_of_nonneg_left hv hr]
    obtain ⟨U,P,hp,hi,hv⟩ := step hb hd hr hr' hh he hs
    have hg := binary_quotient hb U
    have hx : 2^19*(4*r)*4^n ≤ (d+d^2/73)^2 := by
      rw [pow_succ (4:ℝ) n] at hsmall
      exact (show 2^19*(4*r)*4^n ≤ d^2 by linarith only [hsmall]).trans
        (pow_le_pow_left₀ hd.le (le_add_of_nonneg_right (by positivity)) _)
    rw [Nat.cast_succ]
    exact next_bound hd h₁ (ih hg (by positivity) (by positivity) hx hp hi hv
      (le_of_mul_le_mul_right (by rw [one_mul]; exact hi.trans P.e_le) hp))

end Family

end LogRank.Park
