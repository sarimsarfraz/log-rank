module
public import LogRank.AltTuple.Bounds
public import LogRank.AltTuple.Orbit

/-! Small-degree representations of products of large alternating groups have a tuple-fixed vector. -/
@[expose] public section
noncomputable section
namespace LogRank.AltTuple
open Equiv Equiv.Perm Finset
open scoped Classical Pointwise

open GroupEntropy Sections Interaction.Clifford Matrix Subgroup Real
open scoped Matrix ComplexOrder commutatorElement

variable {I : Type} {α : I → Type} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]

open AltProjective

variable [Fintype I] {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- An ordinary unitary representation, possibly reducible, has a nonzero
vector fixed by the pointwise stabilizer of few marked points. -/
theorem tuple (U : URep (∀ i, alternatingGroup (α i)) ι)
    {m : ℕ} (hm : 10^4*(1+log (Fintype.card ι:ℝ))^2 ≤ (m:ℝ))
    (ha : ∀ i, m ≤ 2*Fintype.card (α i)) :
    ∃ (S : ∀ i, Finset (α i)) (v : ι → ℂ), v ≠ 0 ∧
      (∑ i, ((S i).card:ℝ))*log (m:ℝ) ≤ 40*log (Fintype.card ι:ℝ) ∧
      ∀ g : ∀ i, alternatingGroup (α i),
        (∀ i x, x ∈ S i → (g i : Perm (α i)) x = x) → U.mat g *ᵥ v = v := by
  obtain ⟨B,v,h⟩ := maximal_family U
  have hx : 0 ≤ log (Fintype.card ι:ℝ) :=
    log_nonneg (by exact_mod_cast Fintype.card_pos (α := ι))
  have hm' : 1 ≤ m := by
    have : (1:ℝ) ≤ m := by linarith [sq_nonneg (log (Fintype.card ι:ℝ))]
    exact_mod_cast this
  have hc (i : I) := pool_capacity hx hm (ha i)
    ((Nat.cast_le.mpr (count_coord B i)).trans h.count_le)
  refine ⟨marks B,v,h.ne,?_,h.fixed ?_⟩
  · rw [← Nat.cast_sum,h.marks_total]
    exact (orbit_cost hm' (h.orbit fun i => (hc i).1)).trans
      (mul_le_mul_of_nonneg_right (by norm_num) hx)
  intro i
  rw [card_compl,h.marks_card]
  have := (hc i).2
  omega

end LogRank.AltTuple
