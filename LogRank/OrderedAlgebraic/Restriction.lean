module

public import LogRank.OrderedAlgebraic.IntrinsicSpec
public import LogRank.OrderedAlgebraic.Equation
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Testing lines only in the affine hull of the observed points
-/

@[expose] public section
noncomputable section
namespace LogRank.OrderedAlgebraic
open LogRank.Ordered Finset
open scoped Classical

variable {X Y V : Type} [AddCommGroup V] [Module ℝ V] {t m k l r : ℕ}
  {s : ℕ → X → Y → V}

variable {x : X} {y : Y} {z : V}

lemma position_of_lift (ht : 0 < t) (hz : lift t z ∈ pathSpan s t m x y) :
    z ∈ positions s m x y := by
  by_contra hn
  obtain ⟨L,hL,hW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  cases t with
  | zero => omega
  | succ t =>
    let q : Axis V (t+1) := Fin.cons (L,0) (fun _ => (0,1))
    have he (w : V) : lift (t+1) w q = L w := by
      unfold lift q
      rw [Fin.prod_univ_succ]
      simp
    let π : (Axis V (t+1) → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj q
    have hp : pathSpan s (t+1) m x y ≤ π.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      apply LinearMap.mem_ker.mpr
      change lift (t+1) (s j x y) q = 0
      rw [he]
      change L (s j x y) ∈ (⊥ : Submodule ℝ ℝ)
      rw [← hW]
      exact ⟨_,Submodule.subset_span ⟨j,rfl⟩,rfl⟩
    exact hL ((he _).symm.trans (LinearMap.mem_ker.mp (hp hz)))

def substitute {W : Type} [AddCommGroup W] [Module ℝ W] (t : ℕ) (u : V →ₗ[ℝ] W) :
    (Axis V t → ℝ) →ₗ[ℝ] (Axis W t → ℝ) :=
  LinearMap.funLeft ℝ ℝ fun q i => ((q i).1.comp u,(q i).2)

lemma substitute_lift {W : Type} [AddCommGroup W] [Module ℝ W]
    (t : ℕ) (u : V →ₗ[ℝ] W) (z : V) : substitute t u (lift t z) = lift t (u z) := rfl

lemma polynomial_zero {ι : Type} {u : V →ₗ[ℝ] (ι → ℝ)} {p : MvPolynomial ι ℝ}
    (hp : p.totalDegree ≤ t) (he : ∀ j ≤ m, MvPolynomial.eval (u (s j x y)) p = 0)
    (hz : lift t z ∈ pathSpan s t m x y) : MvPolynomial.eval (u z) p = 0 := by
  obtain ⟨L,hL⟩ := equation p hp
  have hs : pathSpan s t m x y ≤ (L.comp (substitute t u)).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact LinearMap.mem_ker.mpr ((hL _).trans (he _ (Nat.le_of_lt_succ j.isLt)))
  exact (hL _).symm.trans (LinearMap.mem_ker.mp (hs hz))

theorem LocalVariety.lineFree {d : ℕ} (h : LocalVariety s t m d) (ht : 0 < t) :
    LineFree s t m := by
  intro x y z v hv
  obtain ⟨_,ι,u,P,hp,hP⟩ := h x y
  have hz : z ∈ positions s m x y := by simpa using position_of_lift ht (hv 0)
  have hv' : z + v ∈ positions s m x y := by simpa using position_of_lift ht (hv 1)
  have hm : v ∈ positions s m x y := by simpa using (positions s m x y).sub_mem hv' hz
  exact hP z hz v hm fun a p he => polynomial_zero (hp p he).1 (hp p he).2 (hv a)

#print axioms LocalVariety.lineFree

end LogRank.OrderedAlgebraic
