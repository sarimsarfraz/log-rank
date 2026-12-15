module
public import LogRank.SolvableSquare.Model

/-!
# Removing a pair under a linear statistic

Averaging over the two erased coordinates is exact. The two-row law
can first be read in reverse order. Once the remainder and the sum
of the two output letters are fixed, the distribution of the input
row is fixed. Thus it suffices to bundle the two letters by sum.
-/
@[expose] public section
noncomputable section
namespace LogRank.SolvableSquare
open Entropy GroupEntropy CharacterMonoid CharacterMonoid.Key MonoidTest Finset
open scoped Classical ComplexConjugate Matrix InnerProductSpace

variable {G A : Type} [Group G] [Fintype G] [Fintype A] {P : Table G A}

open MonoidRows Entropy.Law
variable {I : Type} [Fintype I] [DecidableEq I]


section
variable {M : Type} [Fintype M] [AddCommMonoid M] {j k : I}

def remainder (j k : I) (y : I → M) := ∑ i ∈ (univ.erase j).erase k, y i

omit [Fintype M] in
theorem rest_pair (h : j ≠ k) (y : I → M) :
    rest y j = y k + remainder j k y :=
  (add_sum_erase _ _ (mem_erase.mpr ⟨h.symm,mem_univ k⟩)).symm

omit [Fintype M] in
theorem rem_swap (j k : I) (y : I → M) : remainder j k y = remainder k j y := by
  rw [remainder,remainder,erase_right_comm]

omit [Fintype M] in
theorem total_pair (h : j ≠ k) (y : I → M) :
    ∑ i, y i = y j + y k + remainder j k y := by
  rw [← add_rest y j,rest_pair h,add_assoc]

omit [Fintype M] in
theorem rem_update (j k : I) (y : I → M) (a : M) :
    remainder j k (Function.update y j a) = remainder j k y := by
  refine sum_congr rfl fun i hi => ?_
  exact Function.update_of_ne (mem_erase.mp (mem_erase.mp hi).2).1 _ _

theorem E_pair_rest (η : Law M) (h : j ≠ k) (f : M → M → M → ℝ) :
    (η.samples I).E (fun y => f (y j) (y k) (remainder j k y)) =
      (η.samples I).E (fun y => η.E (fun a => η.E fun b => f a b (remainder j k y))) := by
  calc
    _ = (η.samples I).E (fun y => η.E fun a => f a (y k) (remainder j k y)) := by
      rw [← E_update η j]
      simp only [Function.update_self,Function.update_of_ne h.symm,rem_update]
    _ = _ := by
      rw [← E_update η k]
      refine E_congr _ fun y _ => ?_
      simp only [Function.update_self,rem_swap j k,rem_update]
      rw [E_comm]

end

section
variable {Ω : Type} [Fintype Ω] {V : Type} [AddCommGroup V] [Module ℝ V]

def avgLin (μ : Law Ω) (T : Ω → V →ₗ[ℝ] ℝ) : V →ₗ[ℝ] ℝ := ∑ x, μ x • T x

theorem avgLin_apply (μ : Law Ω) (T : Ω → V →ₗ[ℝ] ℝ) (v : V) :
    avgLin μ T v = μ.E (fun x => T x v) := by
  simp [avgLin,Law.E,LinearMap.sum_apply]

end

variable (η : Law (Key P)) (u : Key P → G → ℂ)

theorem combine (T : Key P → (G → ℂ) →ₗ[ℝ] ℝ) (ht : T bad = 0) :
    η.E (fun a => η.E fun b => T (a+b) (u a*u b)) = ∑ s, T s (bundle η u s) := by
  simp only [Law.E,mul_sum,← mul_assoc]
  rw [← Fintype.sum_prod_type' (fun a b => η a * η b * T (a+b) (u a*u b)),
    ← sum_fiberwise univ (fun p : Key P × Key P => p.1+p.2)]
  refine sum_congr rfl fun s _ => ?_
  by_cases hs : s = bad
  · subst s
    rw [ht,LinearMap.zero_apply]
    exact sum_eq_zero fun p hp => by rw [(mem_filter.mp hp).2,ht,LinearMap.zero_apply,mul_zero]
  rw [bundle,ite_eq_right hs,map_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [(mem_filter.mp hp).2,Complex.coe_smul,map_smul,smul_eq_mul]

theorem bundle_expectation {j k : I} (h : j ≠ k)
    (T : (I → Key P) → Key P → Key P → (G → ℂ) →ₗ[ℝ] ℝ)
    (hz : ∀ X w, T X bad w = 0)
    (ht : ∀ X s w, T X s w (bundle η u s) ≤ size (bundle η u s)) :
    (draw η I).E (fun t => T t.1 (t.2 j + t.2 k) (remainder j k t.2)
      (u (t.2 j)*u (t.2 k))) ≤ ∑ s, size (bundle η u s) := by
  let ρ (s w : Key P) := (η.samples I).condition (fun x => ∑ i, x i = s+w)
  let F (w s : Key P) := avgLin (ρ s w) (fun X => T X s w)
  rw [← E_swap,E_draw]
  have eq : (η.samples I).E (fun y =>
      (Heat.posterior (η.samples I) (fun x => ∑ i, x i) y).E fun x =>
        T x (y j + y k) (remainder j k y) (u (y j)*u (y k))) =
      (η.samples I).E (fun y => F (remainder j k y) (y j + y k) (u (y j)*u (y k))) := by
    refine E_congr _ fun y _ => ?_
    rw [show F (remainder j k y) (y j + y k) =
      avgLin (ρ _ (remainder j k y)) (fun X => T X (y j + y k) (remainder j k y)) from rfl,
      avgLin_apply]
    simp only [Heat.posterior,ρ,total_pair h y]
  refine eq.le.trans ?_
  rw [E_pair_rest η h (fun a b w => F w (a+b) (u a*u b))]
  refine E_le_of_forall_le _ fun y _ => ?_
  have he : F (remainder j k y) bad = 0 := by simp [F,avgLin,hz]
  rw [combine η u _ he]
  refine sum_le_sum fun s _ => ?_
  dsimp only [F]
  rw [avgLin_apply]
  exact E_le_of_forall_le _ fun X _ => ht X _ _

end LogRank.SolvableSquare
