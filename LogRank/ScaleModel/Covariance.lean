module
public import LogRank.ScaleModel.Residual
public import LogRank.SongZhang.Covariance

/-! Positive Gaussian covariance by a polar factorization of the mixed moment.
A positive correction of trace at most twice the terminal tolerance suffices. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real
open scoped Classical Matrix

variable {X V : Type} [Fintype X] [Fintype V] {μ ν : Law X}
  {D c L ε : ℝ} {n : ℕ} {r y f : X → V → ℝ}

lemma Bdd.trace_second (h : Bdd μ r D) : (second μ r).trace ≤ D^2 := by
  rw [← moment_self, moment_trace]
  refine μ.E_le_of_forall_le fun x hx => ?_
  rw [← vnorm_sq]
  exact pow_le_pow_left₀ (vnorm_nn _) (h x hx) _

lemma Bdd.nuclear (h : Bdd μ r D) (g : Bdd μ y L) :
    CubeJets.nuclear (moment μ r y) ≤ D*L := by
  obtain ⟨O, ho, hm⟩ := polar_test (moment μ r y)
  rw [CubeJets.nuclear, ← hm, moment_test]
  have ht : Bdd μ (fun x => Oᵀ *ᵥ y x) L :=
    fun x hx => (vnorm_small ho.transpose _).trans (g x hx)
  exact μ.E_le_of_forall_le fun x hx => (le_abs_self _).trans (h.dot ht x hx)

/-- A one-sided polar decomposition avoids taking a positive spectral part. -/
lemma polar_adjustment (M : Mat V) (h : nuclear M - M.trace ≤ ε) :
    ∃ P : Mat V, P.PosSemidef ∧ P.trace ≤ 2*nuclear M ∧
      (P - (M + Mᵀ)).PosSemidef ∧ (P - (M + Mᵀ)).trace ≤ 2*ε := by
  let H := root (cogram_psd M)
  have hh : H.PosSemidef := root_psd _
  have he : H * Hᵀ = M * Mᵀ := by rw [symm_of_psd hh]; exact root_mul _
  obtain ⟨U, hu, hU⟩ : ∃ U : Mat V, H * U = M ∧ Small U := by
    have hb := factor (show Dom (M * Mᵀ) (H * Hᵀ) by rw [he]; exact Dom.refl _)
    exact ⟨_, hb⟩
  let P := H + Uᵀ * H * U
  have htr : P.trace ≤ 2*nuclear M := by
    have hlo := (le_abs_self _).trans (psd_contract hh (hU.comp hU.transpose))
    rw [Matrix.trace_mul_comm H] at hlo
    change P.trace ≤ 2*H.trace
    rw [trace_add, Matrix.trace_mul_cycle]
    linarith only [hlo]
  refine ⟨P, hh.add (psd_compress hh U), htr, ?_, ?_⟩
  · have hp : P - (M + Mᵀ) = (1-U)ᵀ * H * (1-U) := by
      have hu' : Uᵀ * H = Mᵀ := by rw [← hu, transpose_mul, symm_of_psd hh]
      unfold P
      rw [transpose_sub, transpose_one, Matrix.sub_mul, Matrix.one_mul,
        Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hu, hu']
      abel
    rw [hp]
    exact psd_compress hh _
  · rw [trace_sub, trace_add M, trace_transpose]
    linarith only [htr,h]


/-- A residual satisfying the terminal fit conditions admits a common positive
covariance. The error matrix is positive and has small trace. -/
theorem covariance (hr : Bdd μ r 1) (hy : Bdd μ y 2)
    (h : nuclear (moment μ r y) - (moment μ r y).trace ≤ ε) :
    ∃ Γ : Mat V, Γ.PosSemidef ∧ Γ.trace ≤ 5 ∧
      let Δ := Γ - (second μ r + moment μ r y + moment μ y r)
      Δ.PosSemidef ∧ Δ.trace ≤ 2*ε := by
  obtain ⟨P, hp, ht, hd, he⟩ := polar_adjustment _ h
  refine ⟨second μ r + P, (second_psd μ r).add hp, ?_, ?_⟩
  · rw [trace_add]
    linarith only [hr.trace_second, hr.nuclear hy, ht]
  · dsimp only
    rw [add_assoc (second μ r), add_sub_add_left_eq_sub, ← moment_transpose μ r y]
    exact ⟨hd, he⟩

namespace Dictionary

/-- The fit for the bounded high field, with a uniform conclusion under every
allowed subsequent change of the law. -/
theorem residual_fit (S : Dictionary X V 1) (hS : S.Contractive)
    (hf : Bdd μ f 1) (he : 0 < ε) (he' : ε ≤ 1) (hc : 0 ≤ c) :
    ∃ (ν : Law X) (y : X → V → ℝ),
      Shift μ ν (expense 1 (4/ε) ε c) ∧ S.Mix ν (4/ε) (count 1 (4/ε) ε) y ∧
      Bdd ν (f-y) 1 ∧ Bdd ν y 2 ∧
      ∀ ρ : Law X, Shift ν ρ c →
        (∀ a, S.atom ρ a → |ρ.E (fun x => (f x-y x) ⬝ᵥ a x)| ≤ ε) ∧
          ∃ Γ : Mat V, Γ.PosSemidef ∧ Γ.trace ≤ 5 ∧
            let Δ := Γ - (second ρ (f-y) + moment ρ (f-y) y + moment ρ y (f-y))
            Δ.PosSemidef ∧ Δ.trace ≤ 2*ε := by
  have hL : 0 < 4 / ε := by positivity
  obtain ⟨ν, y, hn, hm, hr, hs⟩ := S.fit le_rfl hL.le he he' hc hf
  have hy : Bdd ν y 2 := by
    simpa only [sub_sub_cancel, one_add_one_eq_two] using (hf.shift hn).sub hr
  refine ⟨ν, y, hn, hm, hr, hy, fun ρ hρ =>
    ⟨fun a ha => (hs.orthogonal hρ hL hS (hf.shift hn) hr ha).trans ?_,
    covariance (hr.shift hρ) (hy.shift hρ) (hs.nuclear_gap hρ hL hS hm)⟩⟩
  rw [div_le_iff₀ hL, mul_div_cancel₀ _ he.ne']
  linarith only [he']

#print axioms residual_fit

end Dictionary
end LogRank.ScaleModel
