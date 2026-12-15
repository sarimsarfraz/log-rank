module

public import LogRank.OrderedAlgebraic.Protocol
public import LogRank.OrderedAlgebraic.Restriction

/-!
# Ambient dimension independent degree bound in the varying affine hulls
-/

@[expose] public section
noncomputable section
namespace LogRank.OrderedAlgebraic
open LogRank.Ordered Finset
open scoped Classical

variable {X Y V : Type} [AddCommGroup V] [Module ℝ V] {t m k l r : ℕ}
  {s : ℕ → X → Y → V}

theorem intrinsic_dimension (hf : LineFree s t m) (x : X) (y : Y) :
    Module.finrank ℝ (pathSpan s t m x y) ≤
      max 1 ((Module.finrank ℝ (positions s m x y) + t).choose t - 1) := by
  let W := positions s m x y
  have : Module.Finite ℝ W := Module.Finite.span_of_finite ℝ (Set.finite_range _)
  let b := Module.finBasis ℝ W
  let A := expand t 0 (fun i => W.subtype (b i))
  have hm (w : W) : lift t w.val ∈ A.range := by
    refine ⟨monomials t (b.repr w),?_⟩
    unfold A
    rw [expand_monomials,zero_add]
    exact congrArg (lift t) (by
      change (∑ i, b.repr w i • W.subtype (b i)) = W.subtype w
      simp_rw [← map_smul]
      rw [← map_sum,b.sum_repr])
  have hs : pathSpan s t m x y ≤ A.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact hm ⟨_,Submodule.subset_span ⟨j,rfl⟩⟩
  have hr : Module.finrank ℝ A.range ≤ (Module.finrank ℝ W + t).choose t := by
    refine (LinearMap.finrank_range_le A).trans_eq ?_
    rw [Module.finrank_pi,Sym.card_sym_eq_choose,Fintype.card_option,Fintype.card_fin,
      show Module.finrank ℝ W + 1 + t - 1 = Module.finrank ℝ W + t by omega]
  rcases subsingleton_or_nontrivial W with h|h
  · have he : (Module.finrank ℝ W + t).choose t = 1 := by
      rw [Module.finrank_zero_of_subsingleton (M := W),zero_add,Nat.choose_self]
    exact (((Submodule.finrank_mono hs).trans hr).trans_eq he).trans (le_max_left _ _)
  obtain ⟨v,hv⟩ := exists_ne (0:W)
  have hlt : pathSpan s t m x y < A.range := by
    refine ⟨hs,fun he => hv (Subtype.ext ?_)⟩
    have hm' (a : ℝ) : lift t (0 + a • v.val) ∈ pathSpan s t m x y := by
      rw [zero_add]
      exact he (hm (a • v))
    exact hf x y 0 v.val hm'
  exact le_max_of_le_right (Nat.le_sub_one_of_lt
    ((Submodule.finrank_lt_finrank_of_lt hlt).trans_le hr))

theorem LocalVariety.thin {d : ℕ} (h : LocalVariety s t m d) (ht : 0 < t) :
    Thin s t m (max 1 ((d+t).choose t - 1)) := by
  intro x y
  refine (intrinsic_dimension (h.lineFree ht) x y).trans ?_
  have hb := Nat.choose_le_choose t (Nat.add_le_add_right (h x y).1 t)
  omega

theorem intrinsic_sums : IntrinsicSums := by
  refine ⟨8192,?_⟩
  intro X Y V _ _ _ _ m c d t s ht h₀ hs hv
  have hb := explicit ht h₀ hs (hv.thin ht) (hv.lineFree ht)
  simpa only [bill,size,show max 1 ((d+t).choose t - 1) - 1 = (d+t).choose t - 2 by omega]
    using hb

#print axioms intrinsic_dimension
#print axioms intrinsic_sums

end LogRank.OrderedAlgebraic
