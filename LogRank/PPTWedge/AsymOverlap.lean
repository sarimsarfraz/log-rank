module
public import LogRank.PPTWedge.AsymAtom

/-! A basis pair contained in a basis triple witnesses equality. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Wedge
open Matrix Finset Equiv
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

namespace Asym

variable {A B H S : Type}
variable [Fintype H] [DecidableEq H]

lemma two_orders (σ : Perm (Fin 2)) (f : Perm (Fin 2) → ℂ) :
    ∑ π, f π = f σ + f (σ * Equiv.swap 0 1) := by
  have hne : σ ≠ σ * Equiv.swap 0 1 := by
    intro he
    have h := congrArg (fun e : Perm (Fin 2) => e 0) he
    simp at h
  have he : ({σ, σ * Equiv.swap 0 1} : Finset (Perm (Fin 2))) = univ := by
    apply eq_univ_of_card
    rw [Fintype.card_perm, Fintype.card_fin]
    simp [hne, Nat.factorial]
  rw [← he, sum_pair hne]

omit [DecidableEq H] in
lemma two_sum (b : Two H) (f : Double H → ℂ) :
    ∑ p, conj (embed (two H) (p,()) b) * f p =
      ∑ σ, phase σ * coeff (Fin 2) * f (order b σ 0, order b σ 1) := by
  have h := embed_sum (two H) b (fun p => f p.1)
  rw [Fintype.sum_prod_type] at h
  simp only [Fintype.sum_unique] at h
  simp only [embed_conj]
  exact h

lemma norm_third (σ : Perm (Fin 2)) :
    ‖2 * phase σ * coeff (Fin 2) * coeff (Fin 3)‖ ^ 2 = (1 / 3 : ℝ) := by
  have h₂ := coeff_sq (F := Fin 2)
  have h₃ := coeff_sq (F := Fin 3)
  norm_num [Fintype.card_perm, Nat.factorial] at h₂ h₃
  apply Complex.ofReal_injective
  rw [Complex.sq_norm, ← Complex.mul_conj]
  simp only [map_mul, map_ofNat, phase_conj, coeff_conj, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat]
  calc
    _ = 1 / 3 * (phase σ * phase σ) * (2 * (coeff (Fin 2) * coeff (Fin 2))) *
        (6 * (coeff (Fin 3) * coeff (Fin 3))) := by ring
    _ = _ := by rw [phase_sq, h₂, h₃]; ring

omit [DecidableEq H] in
lemma overlap_third (a : Three H) (b : Two H) (σ : Perm (Fin 2))
    (he : order a 1 ∘ Fin.castSucc = order b σ) :
    ‖∑ p, conj (embed (two H) (p,()) b) *
        embed (three H) (p,(order a 1 2,())) a‖ ^ 2 = (1 / 3 : ℝ) := by
  rw [two_sum b (fun p => embed (three H) (p,(order a 1 2,())) a), two_orders σ]
  have h₀ : order b σ 0 = order a 1 0 := (congrFun he 0).symm
  have h₁ : order b σ 1 = order a 1 1 := (congrFun he 1).symm
  have ht : three H ((order b σ 0, order b σ 1), order a 1 2, ()) = order a 1 := by
    rw [h₀, h₁]
    funext i
    fin_cases i <;> rfl
  have hs : three H ((order b (σ * Equiv.swap 0 1) 0, order b (σ * Equiv.swap 0 1) 1),
      order a 1 2, ()) = order a (Equiv.swap 0 1) := by
    change three H ((order b σ 1, order b σ 0), order a 1 2, ()) = _
    rw [h₀, h₁]
    funext i
    fin_cases i <;> rfl
  rw [embed_order _ _ _ ht, embed_order _ _ _ hs, ite_eq_left rfl, ite_eq_left rfl, phase_one,
    phase_mul, phase_swap (by decide : (0 : Fin 2) ≠ 1), phase_swap (by decide : (0 : Fin 3) ≠ 1)]
  convert norm_third σ using 3
  ring

end Asym
end LogRank.PPT.Wedge
