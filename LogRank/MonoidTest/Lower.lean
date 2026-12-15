module

public import LogRank.MonoidTest.Covariance

/-!
# Lower bound for a shared finite tensor test

Expose one coordinate's sign family at a time. Each exposure costs
at most a factor four in the ratio of the fourth moment to the
squared second moment. Interpolation and exact isotropy on supported
signals then give the lower estimate.
-/
@[expose] public section
noncomputable section
namespace LogRank.MonoidTest
open GroupEntropy Entropy Entropy.Law Finset
open scoped Classical ComplexConjugate InnerProductSpace Matrix

open Parent (repl repl_at repl_away)
variable {G A : Type} [Group G] [Fintype G] [Fintype A] {P : Table G A}
  {x y z f h k l : G → ℂ}

variable {I : Type} [Fintype I] [DecidableEq I] {X : I → A} {J : Finset I}

omit [Fintype I] in
theorem probes_insert {i : I} (hi : i ∉ J) (ω : Noise I G) (b : G → Bool) :
    probes P X (insert i J) (repl i b ω) = probe (P.chi (X i)) b * probes P X J ω := by
  rw [probes,probes,prod_insert hi,repl_at]
  congr 1
  exact prod_congr rfl fun j hj => by
    rw [repl_away (show j ≠ i from fun h => hi (h ▸ hj))]

theorem probe_ip (x : G → ℂ) (b : G → Bool) (u f : G → ℂ) :
    ip (probe x b * u) f = ∑ g, sgn (b g) * ip u (f * star (bump x g)) := by
  simp only [ip,Pi.mul_apply,Pi.star_apply,Complex.star_def,probe_apply,map_mul,map_sum,
    conj_sgn,sum_mul]
  rw [avg_sum]
  exact sum_congr rfl fun g _ => by
    rw [← avg_mul_left]
    exact avg_congr fun _ => by ring

variable [DecidableEq G]

theorem probes_fourth (P : Table G A) (X : I → A) (J : Finset I) (f : G → ℂ) :
    (uniform (Noise I G)).E (fun ω => ‖ip (probes P X J ω) f‖^4) ≤
      4^J.card * energy (fun ω => ip (probes P X J ω) f) ^2 := by
  induction J using Finset.induction_on generalizing f with
  | empty =>
    simp only [probes,prod_empty,energy,E_const,card_empty,pow_zero,one_mul,
      ← pow_mul,show 2*2=4 by rfl]
    exact le_rfl
  | @insert i J hi ih =>
    rw [card_insert_of_notMem hi]
    refine sign_step i _ (fun g ω =>
      ip (probes P X J ω) (f * star (bump (P.chi (X i)) g))) ?_ J.card (fun g => ih _)
    intro ω b
    rw [probes_insert hi,probe_ip]

theorem test_fourth (P : Table G A) (X : I → A) (J : Finset I) (f : G → ℂ) :
    (uniform (Noise I G)).E (fun ω => ‖test P X J ω f‖^4) ≤
      4^J.card * energy (fun ω => test P X J ω f) ^2 := by
  simp only [test_eq]
  exact probes_fourth P X J _

theorem test_abs_ge (hs : Simple P (part P X univ)) (hf : Supported P X J f) :
    (1/2:ℝ)^J.card * size f ≤ (uniform (Noise I G)).E fun ω => ‖test P X J ω f‖ := by
  have h := interpolate _ _ (test_fourth P X J f)
  rw [size,test_energy_supported hs hf] at h
  exact h

end LogRank.MonoidTest
