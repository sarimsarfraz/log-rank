module

public import LogRank.OrderedAlgebraic.Dimension
public import LogRank.OrderedAlgebraic.CoordinateSpec
public import LogRank.OrderedAlgebraic.Equation

/-!
# Ordinary monomial coordinates preserve all lifted span dimensions
-/

@[expose] public section
noncomputable section
namespace LogRank.OrderedAlgebraic
open LogRank.Ordered Finset
open scoped Classical

variable {X Y V : Type} [AddCommGroup V] [Module ℝ V] {t m k l r : ℕ}
  {s : ℕ → X → Y → V}

variable {ι : Type}

lemma enumerate (α : Sym (Option ι) t) : ∃ d, unordered d = α := by
  rcases α with ⟨s,hs⟩
  have he : s.toList.length = t := by simpa using hs
  subst t
  refine ⟨fun i => s.toList.get (Fin.cast he.symm i),?_⟩
  apply Subtype.ext
  change Multiset.map _ (univ : Finset (Fin _)).val = s
  rw [val_univ_fin,Multiset.map_coe,← List.ofFn_eq_map,
    ← List.ofFn_congr he s.toList.get,List.ofFn_get,Multiset.coe_toList]

def atom : Option ι → ((ι → ℝ) →ₗ[ℝ] ℝ) × ℝ
  | none => (0,1)
  | some i => (LinearMap.proj i,0)

lemma axis_of_sym (α : Sym (Option ι) t) :
    ∃ q : Axis (ι → ℝ) t, ∀ z, lift t z q = monomials t z α := by
  obtain ⟨d,rfl⟩ := enumerate α
  refine ⟨atom ∘ d,fun z => ?_⟩
  rw [monomials_unordered]
  refine prod_congr rfl fun i _ => ?_
  cases h : d i <;> simp [h,atom,entry]

/-- Reading one coordinate per monomial recovers the standard monomial vector. -/
def read (ι : Type) (t : ℕ) :
    (Axis (ι → ℝ) t → ℝ) →ₗ[ℝ] (Sym (Option ι) t → ℝ) :=
  LinearMap.funLeft ℝ ℝ (fun α => (axis_of_sym α).choose)

theorem read_lift (t : ℕ) (z : ι → ℝ) : read ι t (lift t z) = monomials t z :=
  funext fun α => (axis_of_sym α).choose_spec z

variable [Fintype ι]

theorem standard_expand (z : ι → ℝ) (t : ℕ) :
    expand t 0 (Pi.basisFun ℝ ι) (monomials t z) = lift t z := by
  rw [expand_monomials,zero_add]
  have hs := (Pi.basisFun ℝ ι).sum_repr z
  simp only [Pi.basisFun_repr] at hs
  rw [hs]

omit [Fintype ι] in
theorem col_eq (s : ℕ → X → Y → ι → ℝ) (t m : ℕ) (x : X) (y : Y) (j : Fin (m+1)) :
    (table s t m x y).col j = monomials t (s j x y) := by
  ext α
  have he : (fun a : Option ι => a.elim (1:ℝ) (s j x y)) = entry (s j x y) := by
    funext i
    cases i <;> rfl
  exact congrArg (fun f => (α.val.map f).prod) he

theorem span_map_le {E W J : Type} [AddCommGroup E] [AddCommGroup W] [Module ℝ E] [Module ℝ W]
    [Finite J] (f : E →ₗ[ℝ] W) (a : J → E) (b : J → W) (he : ∀ i, f (a i) = b i) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range b)) ≤
      Module.finrank ℝ (Submodule.span ℝ (Set.range a)) := by
  have : Module.Finite ℝ (Submodule.span ℝ (Set.range a)) :=
    Module.Finite.span_of_finite ℝ (Set.finite_range _)
  have h := Submodule.finrank_map_le f (Submodule.span ℝ (Set.range a))
  rwa [Submodule.map_span,← Set.range_comp,show f ∘ a = b from funext he] at h

/-- The rank in the concrete statement is exactly the quantity measured
by the span of all products of affine observations. -/
theorem rank_eq (s : ℕ → X → Y → ι → ℝ) (t m : ℕ) (x : X) (y : Y) :
    (table s t m x y).rank = Module.finrank ℝ (pathSpan s t m x y) := by
  rw [Matrix.rank_eq_finrank_span_cols]
  unfold pathSpan
  refine le_antisymm (span_map_le (read ι t) _ _ ?_)
    (span_map_le (expand t 0 (Pi.basisFun ℝ ι)) _ _ ?_)
  · intro j
    rw [col_eq,read_lift]
  intro j
  rw [col_eq,standard_expand]

theorem lifted_sums_of_algebraic (h : AlgebraicSums) : LiftedSums := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C,?_⟩
  intro X Y ι _ _ _ m c k t s ht h₀ hs hr hp
  exact hC m c k t s ht h₀ hs
    (fun x y => (rank_eq s t m x y).symm.le.trans (hr x y)) (LineFree.of_variety hp)

#print axioms rank_eq
#print axioms lifted_sums_of_algebraic

end LogRank.OrderedAlgebraic
