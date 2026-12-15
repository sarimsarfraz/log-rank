module
public import LogRank.SolvableSquare.Blocks

/-!
# Cancellation for the irreducible part of the sign square

The norm of each bundle is exactly the Fourier weight of its sum.
A reducible product can contribute to many blocks, but its total
weight is bounded by the probability of drawing its two factors.
-/
@[expose] public section
noncomputable section
namespace LogRank.SolvableSquare
open Entropy GroupEntropy CharacterMonoid CharacterMonoid.Key MonoidTest Finset
open scoped Classical ComplexConjugate Matrix InnerProductSpace

variable {G A : Type} [Group G] [Fintype G] [Fintype A] {P : Table G A}

open Table

variable (P) (f : G → Bool)

theorem part_component (c : A) :
    P.expand c (P.hat c (partSum P f c)) = partSum P f c := by
  have hc := bundle_coeff (η:=letters P (base P f)) (coeff_tone P f) (letter c)
  rw [bundle_letter,charVal_letter] at hc
  have hh := hc.smul (P.dim c:ℂ)⁻¹
  rw [inv_smul_smul₀ (P.dim_ne _)] at hh
  exact (coeff_iff_component P c _).mp hh

theorem part_size (c : A) :
    size (bundle (letters P (base P f)) (tone P f) (letter c)) =
      P.weight (∑ a, partSum P f a) c := by
  rw [weight,map_sum,sum_eq_single_of_mem c (mem_univ _)]
  · rw [bundle_letter,size,← part_component P f c,energy_expand,Real.sqrt_sq (norm_nonneg _),
      hat_expand]
  intro a _ ha
  rw [← part_component P f a,P.hat_expand_ne ha]

theorem norm_bundles :
    ∑ s, size (bundle (letters P (base P f)) (tone P f) s) =
      P.magnitude (∑ a, partSum P f a) := by
  rw [sum_keys]
  have h : bundle (letters P (base P f)) (tone P f) bad = 0 := by simp [bundle]
  have hz : size (0 : G → ℂ) = 0 := by simp [size,MonoidTest.energy]
  simp only [h,hz,zero_add,part_size,magnitude]

theorem sum_parts :
    ∑ c, partSum P f c = (∑ a, ∑ b, P.term f a b) - ∑ a, ∑ b,
      if (letter a : Key P) + letter b = bad then P.term f a b else 0 := by
  unfold partSum
  rw [sum_comm,← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm,← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  cases (letter a : Key P) + letter b <;> simp

theorem probability_bad (μ : Law A) :
    (MonoidHeat.walk (letters P μ) 2).prob (fun w => w = bad) =
      ∑ a, ∑ b, if (letter a : Key P) + letter b = bad then μ a * μ b else 0 := by
  rw [Law.prob_E,MonoidHeat.E_walk_succ,MonoidHeat.walk_one,letters,Law.E_push]
  simp only [Law.E_push]
  simp only [Law.E]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun b _ => by by_cases h : (letter a : Key P) + letter b = bad <;> simp [h]

theorem cancellation :
    ∑ s, size (bundle (letters P (base P f)) (tone P f) s) ≤
      (P.magnitude (value f))⁻¹ ^ 2 +
        (MonoidHeat.walk (letters P (base P f)) 2).prob (fun w => w = bad) := by
  rw [norm_bundles,sum_parts,probability_bad]
  refine (P.magnitude_sub_le _ _).trans (add_le_add (P.total_bound f).le ?_)
  refine (P.magnitude_sum_le _ _).trans (sum_le_sum fun a _ =>
    (P.magnitude_sum_le _ _).trans (sum_le_sum fun b _ => ?_))
  by_cases h : (letter a : Key P) + letter b = bad
  · rw [ite_eq_left h,ite_eq_left h]
    exact P.term_bound f a b
  simp [h,magnitude,weight]

end LogRank.SolvableSquare
