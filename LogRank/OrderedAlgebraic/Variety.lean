module

public import LogRank.OrderedAlgebraic.Equation
public import LogRank.OrderedAlgebraic.Dimension

/-!
# Fixed-dimensional consequence for line-free polynomial zero sets
-/

@[expose] public section
noncomputable section
namespace LogRank.OrderedAlgebraic
open LogRank.Ordered Finset
open scoped Classical

variable {X Y V : Type} [AddCommGroup V] [Module ℝ V] {t m k l r : ℕ}
  {s : ℕ → X → Y → V}

/-- In positive dimension a line-free inverse image forces at least one
nontrivial linear relation among the monomial coordinates. The bound of
one also covers the zero-dimensional vector space. -/
theorem LineFree.thin [FiniteDimensional ℝ V] (hf : LineFree s t m) :
    Thin s t m (max 1 ((Module.finrank ℝ V + t).choose t - 1)) := by
  intro x y
  rcases subsingleton_or_nontrivial V with h|h
  · have hn := OrderedAlgebraic.thin s t m x y
    rw [Module.finrank_zero_of_subsingleton (M := V),zero_add,Nat.choose_self] at hn
    exact hn.trans (le_max_left _ _)
  obtain ⟨v,hv⟩ := exists_ne (0:V)
  let b := Module.finBasis ℝ V
  let A := expand t 0 b
  have hm (w : V) : lift t w ∈ A.range := by
    refine ⟨monomials t (b.repr w),?_⟩
    rw [show A = expand t 0 b from rfl,expand_monomials,zero_add,b.sum_repr]
  have hs : pathSpan s t m x y < A.range := by
    constructor
    · apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact hm _
    · exact fun he => hv (hf x y 0 v (fun _ => he (hm _)))
  have hr := (Submodule.finrank_lt_finrank_of_lt hs).trans_le (LinearMap.finrank_range_le _)
  rw [Module.finrank_pi,Sym.card_sym_eq_choose,Fintype.card_option,Fintype.card_fin,
    show Module.finrank ℝ V + 1 + t - 1 = Module.finrank ℝ V + t by omega] at hr
  omega

theorem variety_sums_of_algebraic (h : AlgebraicSums) : VarietySums := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C,?_⟩
  intro X Y ι _ _ _ m c t s ht h₀ hs hp
  have hf := LineFree.of_variety hp
  have hb := hC m c _ t s ht h₀ hs hf.thin hf
  rw [Module.finrank_pi,show max 1 ((Fintype.card ι + t).choose t - 1) - 1 =
      (Fintype.card ι + t).choose t - 2 by omega] at hb
  exact hb

#print axioms LineFree.thin
#print axioms variety_sums_of_algebraic

end LogRank.OrderedAlgebraic
