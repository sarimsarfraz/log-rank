module
public import LogRank.PermNormalizer.Spec

/-! Passing a faithful permutation representation to the ordinary linear dichotomy. -/

@[expose] public section
noncomputable section
namespace LogRank.PermNormalizer
open Subgroup Chief Sections LinearNormalizer MulAction Real
open scoped Classical commutatorElement

variable {D α : Type} [Group D] {r : ℕ} {B : ℝ}
open GroupEntropy
open scoped Matrix
variable [Fintype α]

/-- The permutation representation, with each column indexed by the
point before applying the permutation. -/
def permRep (f : D →* Equiv.Perm α) : URep D α where
  mat :=
    { toFun := fun x => Matrix.of fun i j => if i = f x j then (1:ℂ) else 0
      map_one' := by
        ext i j
        simp [Matrix.one_apply]
      map_mul' := by
        intro x y
        ext i j
        rw [Matrix.mul_apply,Finset.sum_eq_single (f y j)]
        · simp
        · intro k _ hk
          simp [hk]
        · simp }
  inv := by
    intro x
    ext i j
    simp only [MonoidHom.coe_mk,OneHom.coe_mk,Matrix.of_apply,
      Matrix.conjTranspose_apply,map_inv]
    by_cases h : j = f x i
    · rw [h]
      simp
    have hh : i ≠ (f x).symm j := fun e => h (by rw [e]; simp)
    simp [h,hh]

lemma permRep_injective {f : D →* Equiv.Perm α} (hf : Function.Injective f) :
    Function.Injective (permRep f).mat := by
  intro g h he
  apply hf
  ext i
  have hh := congrArg (fun m : Matrix α α ℂ => m (f g i) i) he
  simpa [permRep] using hh

theorem simple_class [Nonempty α] [Finite D] [IsSimpleGroup D] (hd : Dichotomy r B)
    (hn : Fintype.card α ≤ r) (hD : ¬ IsMulCommutative D)
    {f : D →* Equiv.Perm α} (hf : Function.Injective f) :
    Small D B ∨ ∃ k : ℕ, 7 ≤ k ∧ Nonempty (D ≃* alternatingGroup (Fin k)) := by
  apply hd D α hD (permRep f) (permRep_injective hf)
  exact hn.trans (Nat.le_self_pow (by decide : 2 ≠ 0) r)

end LogRank.PermNormalizer
