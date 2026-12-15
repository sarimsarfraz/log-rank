module

public import LogRank.UnitaryBasis.Actions
public import LogRank.UnitaryBasis.Characters
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! A commuting operator has an invariant eigenspace over ℂ. When a nonzero
proper invariant subspace exists, split the trace and continue in two
strictly smaller dimensions. -/
@[expose] public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate Matrix Classical
open Module Finset
namespace LogRank.GroupEntropy.Action

variable {G E : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (U : Action G E)

lemma simple [Nontrivial E]
    (h : ∀ V : Submodule ℂ E, U.Stable V → V ≠ ⊥ → V = ⊤) :
    SimpleChar U.char := by
  refine ⟨finrank ℂ E, finrank_pos, U.coords, ?_, U.char_eq⟩
  let e := LinearMap.toMatrixAlgEquiv (stdOrthonormalBasis ℂ E).toBasis
  intro M hM
  obtain ⟨f,rfl⟩ := e.surjective M
  have ha (g : G) : U.ρ g * f = f * U.ρ g := by
    apply e.injective
    rw [map_mul, map_mul]
    exact (U.coords.mem_inter_iff _ _).mp hM g
  obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue f
  have hs : U.Stable (Module.End.eigenspace f c) := by
    intro g x hx
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    have hm := congrArg (fun t : Module.End ℂ E => t x) (ha g)
    change U.ρ g (f x) = f (U.ρ g x) at hm
    rw [← hm, hx, map_smul]
  have ht := h _ hs (Module.End.hasEigenvalue_iff.mp hc)
  have he : f = c • (1 : Module.End ℂ E) := by
    apply LinearMap.ext
    intro x
    exact Module.End.mem_eigenspace_iff.mp (show x ∈ Module.End.eigenspace f c by rw [ht]; simp)
  exact ⟨c,by rw [he,map_smul,map_one]⟩

def Decomposes (χ : G → ℂ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (f : I → G → ℂ),
    (∀ i, SimpleChar (f i)) ∧ ∀ g, χ g = ∑ i, f i g

lemma Decomposes.add {χ ψ θ : G → ℂ} (hχ : Decomposes χ) (hψ : Decomposes ψ)
    (h : ∀ g, θ g = χ g + ψ g) : Decomposes θ := by
  obtain ⟨I,_,f,hf,he⟩ := hχ
  obtain ⟨J,_,t,ht,he'⟩ := hψ
  refine ⟨I ⊕ J, inferInstance, Sum.elim f t, Sum.rec hf ht, fun g => ?_⟩
  simp [h,he,he',Fintype.sum_sum_type]

theorem split_all : Decomposes U.char := by
  induction hn : finrank ℂ E using Nat.strong_induction_on generalizing E with
  | ind n ih =>
    cases subsingleton_or_nontrivial E with
    | inl h =>
      refine ⟨Empty, inferInstance, fun i => isEmptyElim i, fun i => isEmptyElim i, fun g => ?_⟩
      have he : U.ρ g = 0 := LinearMap.ext fun _ => Subsingleton.elim _ _
      simp [char,he]
    | inr h =>
      by_cases hs : ∀ V : Submodule ℂ E, U.Stable V → V ≠ ⊥ → V = ⊤
      · exact ⟨Unit, inferInstance, fun _ => U.char, fun _ => U.simple hs, fun _ => by simp⟩
      push Not at hs
      obtain ⟨V,hV,hb,ht⟩ := hs
      have hv : 0 < finrank ℂ V :=
        finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hb)
      have hm := V.finrank_add_finrank_orthogonal
      have h₁ : finrank ℂ V < n := by rw [← hn]; exact Submodule.finrank_lt ht
      have h₂ : finrank ℂ Vᗮ < n := by omega
      exact (ih _ h₁ (U.restrict hV) rfl).add (ih _ h₂ (U.restrict hV.orthogonal) rfl)
        (U.char_split hV)

end LogRank.GroupEntropy.Action
