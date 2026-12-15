module

public import LogRank.Nilpotent.Lines
public import Mathlib.RingTheory.IntegralDomain

/-!
# Orbit size and detection of the action

On a fixed line the scalars form a finite cyclic group. Bounding all
eigenvalue orders therefore bounds the number of vectors in the line
orbit. For an irreducible block, the orbit of every nonzero vector
detects every matrix entry by ordinary coefficient orthogonality.
-/
@[expose] public section
noncomputable section
open scoped Classical Matrix ComplexConjugate
open Finset Matrix LogRank.GroupEntropy
namespace LogRank.Nilpotent

variable {G ι : Type} [Group G] [Finite G] [Fintype ι] [DecidableEq ι]
  {U : URep G ι} {v : ι → ℂ}

def orbit (U : URep G ι) (v : ι → ℂ) := Set.range (fun g => act U g v)

instance finite_orbit (U : URep G ι) (v : ι → ℂ) : Finite (orbit U v) :=
  Set.finite_range _

lemma line_character (U : URep G ι) (hv : v ≠ 0) :
    ∃ χ : line U v →* ℂˣ, ∀ j : line U v, act U j v = (χ j : ℂ) • v := by
  choose c hc using fun j : line U v => mem_line.mp j.property
  have h1 : c 1 = 1 := by
    apply smul_left_injective ℂ hv
    simpa using (hc 1).symm
  have hm (x y : line U v) : c (x*y) = c x * c y := by
    apply smul_left_injective ℂ hv
    change c (x*y) • v = (c x * c y) • v
    rw [← hc, Subgroup.coe_mul, act_mul, hc, map_smul, hc, mul_comm, mul_smul]
  let φ : line U v →* ℂ := ⟨⟨c,h1⟩,hm⟩
  exact ⟨φ.toHomUnits, hc⟩

lemma orbit_size {m : ℕ} (hv : v ≠ 0)
    (he : ∀ (g : G) (z : ℂ), act U g v = z • v → orderOf z ≤ m) :
    Nat.card (orbit U v) ≤ (line U v).index * m := by
  obtain ⟨χ,hχ⟩ := line_character U hv
  let _ : Finite χ.range := Finite.of_surjective _ χ.rangeRestrict_surjective
  have hr : Nat.card χ.range ≤ m := by
    obtain ⟨a,ha⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := χ.range)
    obtain ⟨g,hg⟩ := χ.rangeRestrict_surjective a
    rw [← ha, ← orderOf_injective χ.range.subtype χ.range.subtype_injective,
      ← orderOf_units, ← hg]
    exact he g _ (hχ g)
  let F (p : (G ⧸ line U v) × χ.range) : orbit U v :=
    ⟨(p.2.val : ℂ) • act U p.1.out v, by
      obtain ⟨j,hj⟩ := MonoidHom.mem_range.mp p.2.property
      exact ⟨p.1.out * j, by dsimp only; rw [act_mul, hχ, map_smul, hj]⟩⟩
  have hsurj : Function.Surjective F := by
    rintro ⟨_,g,rfl⟩
    let q : G ⧸ line U v := QuotientGroup.mk g
    let j : line U v := ⟨q.out⁻¹ * g, QuotientGroup.eq.mp (Quotient.out_eq q)⟩
    refine ⟨(q, χ.rangeRestrict j), Subtype.ext ?_⟩
    change (χ j : ℂ) • act U q.out v = act U g v
    rw [← map_smul, ← hχ, ← act_mul, show q.out * (j : G) = g from mul_inv_cancel_left _ _]
  refine (Nat.card_le_card_of_surjective F hsurj).trans ?_
  rw [Nat.card_prod, Subgroup.index_eq_card]
  exact Nat.mul_le_mul_left _ hr

def Detects (U : URep G ι) (v : ι → ℂ) : Prop :=
  ∀ g, (∀ y : G, act U g (act U y v) = act U y v) → U.mat g = 1

section Table

variable {A : Type} [Fintype A] [Fintype G] (P : Table G A) (a : A)

omit [Finite G] in
lemma matrix_coefficient (v : Fin (P.dim a) → ℂ) (i k l : Fin (P.dim a)) :
    ∑ y, act (P.rep a) y v i * conj ((P.rep a).mat y k l) =
      if i = k then (Fintype.card G : ℂ) / (P.dim a : ℂ) * v l else 0 := by
  simp only [act_eq, mulVec, dotProduct, sum_mul]
  rw [sum_comm]
  simp_rw [mul_right_comm _ _ (conj _), ← sum_mul, P.entry_orth]
  by_cases h : i = k
  · simp [h, ite_mul]
  simp [h]

omit [Finite G] in
lemma detects {v : Fin (P.dim a) → ℂ} (hv : v ≠ 0) :
    Detects (P.rep a) v := by
  obtain ⟨l,hl⟩ : ∃ l, v l ≠ 0 := Function.ne_iff.mp hv
  let C := (Fintype.card G : ℂ) / (P.dim a : ℂ) * v l
  have hC : C ≠ 0 := mul_ne_zero
    (div_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (P.dim_ne a)) hl
  intro g h
  ext i k
  have hs : ∑ y, act (P.rep a) g (act (P.rep a) y v) i * conj ((P.rep a).mat y k l) =
      if i = k then C else 0 := by
    simp_rw [h]
    exact matrix_coefficient P a v i k l
  have hex (y : G) : act (P.rep a) g (act (P.rep a) y v) i =
      ∑ j, (P.rep a).mat g i j * act (P.rep a) y v j := rfl
  simp only [hex, sum_mul, mul_assoc] at hs
  rw [sum_comm] at hs
  simp_rw [← mul_sum, matrix_coefficient] at hs
  apply mul_right_cancel₀ hC
  simpa only [C, Matrix.one_apply, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true,
    ite_mul, one_mul, zero_mul] using hs

end Table
end LogRank.Nilpotent
