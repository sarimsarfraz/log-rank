module
public import LogRank.Degree
public import LogRank.LinearSpec
public import LogRank.SimpleDegree.Symplectic

/-! Direct applications of the quadratic estimate to finite-field matrix groups. -/
@[expose] public section
noncomputable section
namespace LogRank.Degree
open GroupEntropy AltChart Layers LinearNormalizer Chief Charts Real
open scoped Classical Matrix

variable {G H S ι : Type} [Group G] [Group H] [Group S] [Fintype ι] [DecidableEq ι]
  {r : ℕ} {B : ℝ}

open SimpleDegree Matrix
open scoped MatrixGroups

lemma of_constant (c : ℝ) (hc : c ≤ 10^6)
    (h : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι],
      ∀ ρ : S →* Matrix ι ι ℂ, Function.Injective ρ → (∀ g, ρ g⁻¹ = (ρ g)ᴴ) →
        log (Nat.card S:ℝ) ≤ c * log (2*(Fintype.card ι:ℝ))^2) : QuadraticDegree S := by
  intro ι _ _ _ ρ hi hu
  exact (h ι ρ hi hu).trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _))

lemma transport (e : G ≃* H) (h : QuadraticDegree H) : QuadraticDegree G := by
  intro ι _ _ _ ρ hi hu
  rw [Nat.card_congr e.toEquiv]
  exact h ι (ρ.comp e.symm.toMonoidHom) (hi.comp e.symm.injective)
    (fun g => by simp only [MonoidHom.comp_apply,map_inv,hu])

lemma small (h : log (Nat.card S:ℝ) ≤ 10^5) : QuadraticDegree S := by
  intro ι _ _ _ ρ _ _
  have hl := TwoThirds.half_le_log (Fintype.card_pos (α := ι))
  nlinarith only [h,hl,sq_nonneg (log (2*(Fintype.card ι:ℝ)) - 1/2)]

lemma linear (h : LinearFactor S) : QuadraticDegree S := by
  obtain ⟨F,_,_,n,hn,⟨e⟩⟩ := h
  apply transport e
  apply of_constant 18 (by norm_num)
  intro ι _ _ _ ρ hi hu
  exact psl_order (by rw [Fintype.card_fin]; exact hn) ρ hi hu

lemma symplectic (h : SymplecticFactor S) : QuadraticDegree S := by
  obtain ⟨F,_,_,n,⟨e⟩⟩ := h
  apply transport e
  apply of_constant 72 (by norm_num)
  intro ι _ _ _ ρ hi hu
  exact psp_order ρ hi hu

lemma listed (h : ListedFactor S) : QuadraticOrAlt S := by
  rcases h with h|h|h|h
  · exact Or.inl h
  · exact Or.inr (linear h)
  · exact Or.inr (symplectic h)
  · exact Or.inr (small h)

end LogRank.Degree

namespace LogRank

theorem listed_two_thirds : ListedTwoThirds := by
  intro G _ _ h
  exact quadratic_factor_two_thirds G
    (fun H hh S _ _ hn p hp => Degree.listed (h H hh S hn p hp))

end LogRank
