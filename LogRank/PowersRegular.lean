module

public import LogRank.PowersRegular.Volume
public import LogRank.PowersRegular.Normalize

/-!
# Regularizing finite integer ensembles
-/

@[expose] public section
noncomputable section
namespace LogRank.PowersRegular
open Entropy Entropy.Law PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X ι : Type} [Fintype X] [Fintype ι] [DecidableEq ι]
variable {a : X → ι → ℝ} {p₀ p q : Law X} {T F : Mat ι} {η β K : ℝ}

/-- All the original dimensions can be retained. The only change to
the law after minimization is to restrict to a set of mass at least
three quarters. -/
theorem full_dimension (p₀ : Law X) (a : X → ι → ℝ)
    (hR : 16 ≤ Fintype.card ι) (hK : 10^12 ≤ K)
    (ha : Ternary a) (hs : Spread p₀ a K) :
    ∃ e : Ensemble X ι, e.Isotropic 4 ∧ e.Cap 100 (10^8)⁻¹ K ∧
      ∃ T : Mat ι, ∀ x, ∃ b : ℝ, e.s x = b • (T *ᵥ a x) := by
  have hR' : 16 ≤ (Fintype.card ι:ℝ) := by exact_mod_cast hR
  have h₀ : 0 < (Fintype.card ι:ℝ) := by linarith only [hR']
  have hη := jitter_pos h₀
  obtain ⟨p,hp⟩ := exists_optimal p₀ a hη (K / Fintype.card ι)
  obtain ⟨T,hT⟩ := whiten (ridge_pd a p hη)
  have he := effective_dimension hp hT hR' (by linarith only [hK]) ha hs
  obtain ⟨e,hi,hc,ht⟩ := normalize hp hη hK h₀ hT he
  exact ⟨e,hi,hc,T,ht⟩

theorem regularize : Regularization := by
  intro X ι _ _ _ p₀ a K hR hK ha hs
  let r := Fintype.card ι
  let d : ι ≃ Fin r := Fintype.equivFin ι
  let L := LinearMap.funLeft ℝ ℝ d.symm
  have hi : Function.Injective L := by
    intro u v he
    funext i
    have hm : u (d.symm (d i)) = v (d.symm (d i)) := congrFun he (d i)
    simpa using hm
  let a' : X → Fin r → ℝ := L ∘ a
  have hs' : Spread p₀ a' K := by
    intro S hS
    rw [Fintype.card_fin] at hS ⊢
    obtain ⟨T,hT,hc,ht⟩ := hs S hS
    exact ⟨T,hT,hc,ht.map' L (LinearMap.ker_eq_bot.mpr hi)⟩
  have hR' : 16 ≤ Fintype.card (Fin r) := by rw [Fintype.card_fin]; exact hR
  obtain ⟨e,h₁,h₂,T,h₃⟩ := full_dimension p₀ a' hR' hK (fun x i => ha x (d.symm i)) hs'
  refine ⟨r,by unfold r; omega,le_rfl,e,h₁,h₂,T.submatrix id d,?_⟩
  intro x
  obtain ⟨b,hb⟩ := h₃ x
  refine ⟨b,hb.trans (congrArg (b • ·) ?_)⟩
  funext i
  change (∑ j, T i j * a x (d.symm j)) = ∑ j, T i (d j) * a x j
  simpa only [Equiv.symm_apply_apply] using
    (d.sum_comp (fun j => T i j * a x (d.symm j))).symm

end LogRank.PowersRegular
