module
public import LogRank.SpanWalkSpec
public import LogRank.Ordered.Projected

/-! A common basis of projected displacements, chosen from the actual steps. -/
@[expose] public section
noncomputable section
namespace LogRank.SpanWalk
open Finset Ordered TwoThirds
open scoped Classical

variable {X Y Z I E : Type} {S A U : Finset X} {T B V : Finset Y}
  {a b c d k l m n p q r t D : ℕ}

variable [AddCommGroup E] [Module ℝ E] {s : ℕ → X → Y → E}


theorem narrow (s : ℕ → X → Y → E) (m : ℕ) : Narrow s m (width s m) := by
  intro L
  let F : (X → Y → E) →ₗ[ℝ] (X → Y → ℝ) :=
    { toFun := fun g x y => L (g x y)
      map_add' := fun g h => funext fun x => funext fun y => map_add L (g x y) (h x y)
      map_smul' := fun a g => funext fun x => funext fun y => map_smul L a (g x y) }
  let g (i : Fin m) := fun x y => s (i.val+1) x y - s i.val x y
  have : Module.Finite ℝ (Submodule.span ℝ (Set.range g)) :=
    Module.Finite.span_of_finite ℝ (Set.finite_range _)
  have hh := Submodule.finrank_map_le F (Submodule.span ℝ (Set.range g))
  rw [Submodule.map_span, ← Set.range_comp] at hh
  have he : F ∘ g = fun i x y => L (s (i.val+1) x y) - L (s i.val x y) :=
    funext fun i => funext fun x => funext fun y => map_sub L _ _
  rw [he] at hh
  exact hh

theorem Narrow.expand (h : Narrow s m q) (L : E →ₗ[ℝ] ℝ) :
    ∃ (J : Type) (_ : Fintype J) (u : J → Fin m), Fintype.card J ≤ q ∧
      ∀ l r, l ≤ m → r ≤ m → ∃ v : J → ℝ, ∀ x y,
        L (delta s l r x y) = ∑ j, v j * L (delta s (u j) ((u j).val+1) x y) := by
  let f (i : ℕ) (x : X) (y : Y) := L (s i x y)
  let g (i : Fin m) := f (i.val+1) - f i.val
  obtain ⟨J,u,hu,hspan,hli⟩ := exists_linearIndependent' ℝ g
  let : Fintype J := Fintype.ofInjective u hu
  refine ⟨J,inferInstance,u,?_,?_⟩
  · rw [linearIndependent_iff_card_eq_finrank_span.mp hli]
    change Module.finrank ℝ (Submodule.span ℝ (Set.range (g ∘ u))) ≤ q
    rw [hspan]
    exact h L
  let M := Submodule.span ℝ (Set.range g)
  have hp (i : ℕ) (hi : i ≤ m) : f i - f 0 ∈ M := by
    rw [← sum_range_sub]
    refine M.sum_mem fun j hj => ?_
    exact Submodule.subset_span (Set.mem_range_self (f := g) ⟨j,(mem_range.mp hj).trans_le hi⟩)
  intro l r hl hr
  have he : f r - f l ∈ Submodule.span ℝ (Set.range (g ∘ u)) := by
    rw [hspan]
    simpa only [sub_sub_sub_cancel_right] using M.sub_mem (hp r hr) (hp l hl)
  obtain ⟨v,hv⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp he
  refine ⟨v,fun x y => ?_⟩
  simpa only [Function.comp_apply,Finset.sum_apply,Pi.smul_apply,Pi.sub_apply,
    smul_eq_mul,g,f,delta,map_sub] using (congrFun (congrFun hv x) y).symm

theorem Narrow.family (h : Narrow s m q) (L : E →ₗ[ℝ] ℝ)
    (u v : I → ℕ) (hu : ∀ i, u i ≤ m) (hv : ∀ i, v i ≤ m) :
    Factors (fun i (z : X × Y) => L (delta s (u i) (v i) z.1 z.2)) q := by
  obtain ⟨J,iJ,a,hc,he⟩ := h.expand L
  choose w hw using fun i => he (u i) (v i) (hu i) (hv i)
  exact ⟨J,iJ,hc,fun j i => w i j,
    fun j z => L (delta s (a j) ((a j).val+1) z.1 z.2),fun i z => hw i _ _⟩

theorem Narrow.scalar (h : Narrow s m q) (hs : VectorSteps s m c) (hd : size q c ≤ d)
    (L : E →ₗ[ℝ] ℝ) (hl : l ≤ m) (hr : r ≤ m) :
    Factors (fun x y => L (delta s l r x y)) (2^d) := by
  obtain ⟨J,iJ,u,hc,he⟩ := h.expand L
  obtain ⟨v,hv⟩ := he l r hl hr
  have hg (j : J) : Factors (fun x y => L (delta s (u j) ((u j).val+1) x y)) (2^c) :=
    ((hs _ (u j).isLt).map (fun z _ => L z)).factors
  simp_rw [hv]
  refine (Factors.total univ _ (fun j _ => (hg j).scale (v j))).relax ?_
  rw [card_univ]
  exact (Nat.mul_le_mul_right _ (show Fintype.card J ≤ 2+q by omega)).trans (size_bound hd)

end LogRank.SpanWalk
