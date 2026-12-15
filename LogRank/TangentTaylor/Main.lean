module
public import LogRank.TangentTaylor.Scalar
public import LogRank.TangentTaylor.Split

/-!
# Taylor expansion with an unrestricted complement at the cutoff
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open ScaleTransfer.Coord Entropy.Law Prune Transport
open scoped Classical Matrix Kronecker ComplexOrder

namespace Taylor

variable {A I : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
  {R T : Finset A} {w : Words I R → ℂ} {x y z : I → ℂ} {f : (A → I) → ℂ}
  {S Z a b : ℝ} {p : ℕ}

theorem term_bound (hS : 1 ≤ S) (hZ : 1 ≤ Z)
    (hx : cnorm x ≤ 1) (hy : cnorm y ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a^2+b^2 ≤ 1)
    (he : x = (a:ℂ) • y + (b:ℂ) • z)
    (h₀ : Initial f p S Z y z) (hp : Remainder f p S Z z)
    (hR : R.card < p) (hw : cnorm w ≤ 1) (hT : T.card ≤ p)
    (hd : Disjoint T R) (U : Finset A) (hu : U ⊆ (T ∪ R)ᶜ) :
    ‖term f R T U w x y z‖ ≤ bound S Z R.card T.card U.card := by
  induction U using Finset.induction_on generalizing T with
  | empty =>
    rcases hT.eq_or_lt with ht | ht
    · exact (term_cut hd ht hp hw hx hy _).trans (bound_cut hS hZ _ _ _)
    · rw [term_empty, card_empty, bound_zero]
      exact h₀ T R hd ht hR w hw
  | @insert i U hi ih =>
    rcases hT.eq_or_lt with ht | ht
    · exact (term_cut hd ht hp hw hx hy _).trans (bound_cut hS hZ _ _ _)
    have hi' := hu (mem_insert_self i U)
    have h₁ : i ∉ T := fun h => mem_compl.mp hi' (mem_union_left _ h)
    have h₂ : i ∉ R := fun h => mem_compl.mp hi' (mem_union_right _ h)
    have hsub : U ⊆ (T ∪ R)ᶜ := (subset_insert i U).trans hu
    have hsub' : U ⊆ (insert i T ∪ R)ᶜ := by
      intro j hj
      refine mem_compl.mpr fun h => ?_
      rcases mem_union.mp h with ht'|hr
      · rcases mem_insert.mp ht' with rfl|h
        · exact hi hj
        · exact mem_compl.mp (hsub hj) (mem_union_left _ h)
      · exact mem_compl.mp (hsub hj) (mem_union_right _ hr)
    have hc : (insert i T).card ≤ p := by rw [card_insert_of_notMem h₁]; omega
    have hd' : Disjoint (insert i T) R := disjoint_insert_left.mpr ⟨h₂,hd⟩
    have h := ih hc hd' hsub'
    rw [card_insert_of_notMem h₁] at h
    rw [term_step f w z he hi' hi, card_insert_of_notMem hi]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
    exact (add_le_add (mul_le_mul_of_nonneg_left (ih hT hd hsub) ha)
      (mul_le_mul_of_nonneg_left h hb)).trans (bound_succ hS hZ hab _ _ _)

end Taylor

theorem taylor_expansion : Expand := by
  intro A I _ _ _ _ p S Z a b f x y z _ hS hZ hA hx hy _ ha hb hab he h₀ hp R hR w hw
  rw [← Taylor.term_start f R w x y z]
  have hn : (Rᶜ.card:ℝ) ≤ S := (Nat.cast_le.mpr (card_le_univ _)).trans hA
  refine le_trans ?_ (Taylor.bound_final hS hZ R.card _ hn)
  exact Taylor.term_bound (by linarith only [hS]) hZ hx hy ha hb hab he h₀ hp hR hw
    (by simp) (by simp) _ (by simp)

end LogRank.TangentArity.Cut
