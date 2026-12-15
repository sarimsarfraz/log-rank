module

public import LogRank.ComponentTest.Average

/-!
# Spanning matrices from a scalar commutant
-/

@[expose] public section
noncomputable section
namespace LogRank.ComponentTest
open GroupEntropy Interaction.Tensor Interaction.Clifford Finset Subgroup
open scoped Classical Matrix ComplexConjugate commutatorElement

variable {G Q ι κ A : Type} [Group G] [Group Q]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {φ : G →* Q} {K : Subgroup G} {L : Subgroup Q} {U : URep G ι} {V : URep G κ}

variable [Fintype G] [Nonempty ι]

lemma scalar_average (h : U.Scalar) (M : Matrix ι ι ℂ) :
    U.averager U M = (M.trace / (Fintype.card ι : ℂ)) • (1 : Matrix ι ι ℂ) := by
  obtain ⟨c,hc⟩ := h _ (U.averager_mem U M)
  have ht := U.trace_averaged M
  rw [hc,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul] at ht
  rw [hc,← ht,mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

lemma sum_entry (h : U.Scalar) (i j : ι) :
    (∑ g, conj (U.mat g i j) • U.mat g) =
      ((Fintype.card G:ℂ) / Fintype.card ι) • Matrix.single i j (1:ℂ) := by
  ext k l
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply,smul_eq_mul]
  have he : (Matrix.single l j (1:ℂ)).trace = if j = l then 1 else 0 := by
    rw [Matrix.trace,sum_eq_single_of_mem l (mem_univ _)]
    · simp [Matrix.single_apply]
    intro x _ hx
    simp [Ne.symm hx]
  simp_rw [mul_comm (conj _),U.averager_entry U k l i j,scalar_average h,he,
    Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,Matrix.single_apply]
  by_cases h₁ : i = k <;> by_cases h₂ : j = l <;>
    simp [h₁,h₂,Ne.symm,div_eq_mul_inv]

/-- Coefficient orthogonality spans the complete matrix algebra. -/
theorem scalar_span (h : U.Scalar) :
    Submodule.span ℂ (Set.range U.mat) = ⊤ := by
  rw [eq_top_iff,← (Matrix.stdBasis ℂ ι ι).span_eq]
  refine Submodule.span_le.mpr ?_
  rintro X ⟨⟨i,j⟩,rfl⟩
  rw [Matrix.stdBasis_eq_single]
  have hz : (Fintype.card G:ℂ) / Fintype.card ι ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  refine (Submodule.smul_mem_iff _ hz).mp ?_
  rw [← sum_entry h]
  exact Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _ (Submodule.subset_span
    (Set.mem_range_self g))

lemma endo_of_avg {C N : Subgroup G} (h : (U.restrict C).Scalar)
    (havg : ∀ s ∈ C, avg U K s ∈ (U.restrict N).inter (U.restrict N)) :
    (U.restrict K).inter (U.restrict K) ≤ (U.restrict N).inter (U.restrict N) := by
  intro M hM
  have hsp : M ∈ Submodule.span ℂ (Set.range (U.restrict C).mat) := by rw [scalar_span h]; trivial
  rw [← ((U.restrict K).averager_proj (U.restrict K)).map_id M hM]
  clear hM
  induction hsp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g,rfl⟩ := hx
    exact havg _ g.property
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

end LogRank.ComponentTest
