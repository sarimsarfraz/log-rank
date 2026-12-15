module

public import LogRank.TensorTest.Basic

/-! Combining probes with an independent overall sign makes the second
moments additive. A bound uniform over centers survives further summands. -/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.TensorTest

open Parent

variable {I V : Type} [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {P Q : Probe I} {δ ε C D : ℝ}

def zeroProbe (I : Type) : Probe I where
  Ω := Unit
  p _ := 1
  law := ⟨fun _ => zero_le_one, by simp⟩
  g _ _ := 0

lemma zero_bounded (I : Type) [Fintype I] : Bounded (zeroProbe I) 0 := by
  intro V _ _ v
  simp [avg, zeroProbe, contract]

def combine (P Q : Probe I) (c : ℝ) : Probe I where
  Ω := P.Ω × Q.Ω × Bool
  p ω := P.p ω.1 * (Q.p ω.2.1 * fair ω.2.2)
  law := law_pair P.law (law_pair Q.law law_fair)
  g ω i := P.g ω.1 i + sign ω.2.2 * (c * Q.g ω.2.1 i)

lemma combine_avg (P Q : Probe I) (c : ℝ) (v : I → V) (F : V → ℝ) :
    avg (combine P Q c).p (fun x => F (contract ((combine P Q c).g x) v)) =
      avg P.p (fun x => avg Q.p (fun y => avg fair (fun b =>
        F (contract (P.g x) v + sign b • c • contract (Q.g y) v)))) := by
  simp only [← avg_pair]
  apply avg_ext
  rintro ⟨x, y, b⟩
  simp only [combine, contract_add, contract_scale]

lemma Bounded.combine (hp : Bounded P C) (hq : Bounded Q D) (c : ℝ) :
    Bounded (combine P Q c) (C + c ^ 2 * D) := by
  intro V _ _ v
  rw [combine_avg _ _ _ _ (fun x => ‖x‖ ^ 2)]
  simp only [avg_sq_sign, norm_scale_sq, avg_add, avg_const Q.law, avg_const P.law, avg_smul]
  rw [add_mul, mul_assoc]
  exact add_le_add (hp V v) (mul_le_mul_of_nonneg_left (hq V v) (sq_nonneg _))

lemma Thin.combine_left (hp : Thin P δ ε) (Q : Probe I) (c : ℝ) :
    Thin (combine P Q c) δ ε := by
  intro V _ _ v hv z
  rw [combine_avg _ _ _ _ (fun x => mark (‖z + x‖ ^ 2 ≤ δ * energy v)), avg_comm]
  refine (avg_mono Q.law ?_).trans_eq (avg_const Q.law ε)
  intro y
  rw [avg_comm]
  refine (avg_mono law_fair ?_).trans_eq (avg_const law_fair ε)
  intro b
  simpa only [add_assoc, add_comm (sign b • c • contract (Q.g y) v)] using
    hp V v hv (z + sign b • c • contract (Q.g y) v)

lemma Thin.scale (hp : Thin P δ ε) (c : ℝ) (hc : c ≠ 0) (v : I → V) (hv : 0 < energy v) (z : V) :
    avg P.p (fun x => mark (‖z + c • contract (P.g x) v‖ ^ 2 ≤ c ^ 2 * δ * energy v)) ≤ ε := by
  refine le_trans (le_of_eq (avg_ext ?_)) (hp V v hv (c⁻¹ • z))
  intro x
  rw [show z + c • contract (P.g x) v = c • (c⁻¹ • z + contract (P.g x) v) by
      rw [smul_add, smul_inv_smul₀ hc], norm_scale_sq, mul_assoc,
    mul_le_mul_iff_right₀ (sq_pos_of_ne_zero hc)]

lemma Thin.combine_right (hq : Thin Q δ ε) (P : Probe I) {c : ℝ} (hc : c ≠ 0) :
    Thin (combine P Q c) (c ^ 2 * δ) ε := by
  intro V _ _ v hv z
  rw [combine_avg _ _ _ _ (fun x => mark (‖z + x‖ ^ 2 ≤ c ^ 2 * δ * energy v))]
  refine (avg_mono P.law ?_).trans_eq (avg_const P.law ε)
  intro x
  rw [avg_comm]
  refine (avg_mono law_fair ?_).trans_eq (avg_const law_fair ε)
  intro b
  have hs : sign b ≠ 0 := by cases b <;> simp
  have hs₂ : sign b ^ 2 = 1 := by cases b <;> simp
  simpa only [mul_smul, add_assoc, mul_pow, hs₂, one_mul] using
    hq.scale (sign b * c) (mul_ne_zero hs hc) v hv (z + contract (P.g x) v)

end LogRank.TensorTest
