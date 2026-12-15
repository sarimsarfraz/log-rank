module
public import LogRank.TangentQuantum.Diffuse

/-! Dimension loss and an admissible approximation for normalized coherent outputs. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


variable {K e D τ : ℝ} {m : ℕ} {s : Signal μ S} {f : X → E → ℝ}
  {A : Matrix (U × Y × S) E ℝ}

def cost (m : ℕ) (D τ : ℝ) := price m D (τ^4/4)

lemma cost_pos (hm : 1 ≤ m) (hτ : 0 < τ) : 0 < cost m D τ := by
  unfold cost price
  positivity

lemma recover {r : ℝ} (hτ : 0 < τ) (h : r ^ 2 ≤ √(4 * (τ ^ 4 / 4))) : r ≤ τ := by
  rw [show 4 * (τ ^ 4 / 4) = (τ^2)^2 by ring, Real.sqrt_sq (sq_nonneg _)] at h
  exact le_of_sq_le_sq h hτ.le

lemma Program.marginal (p : Program U Y s f K e D m)
    (ha : Op A 1) (ht : Op (√(Fintype.card U : ℝ) • tilt A) 1)
    (hτ : 0 < τ) (hl : τ ≤ 1) :
    ∃ C : Mat (U × Y), Admissible C (√(cost m D τ)) ∧
      rms μ (fun x => observe A s f x - C *ᵥ observe A s f x) ≤ τ := by
  have hp := cost_pos (D := D) p.copies hτ
  have hu : 0 < (Fintype.card U : ℝ) := by exact_mod_cast p.mark
  have hb := (p.bdd ha).trace_second
  rw [one_pow] at hb
  obtain ⟨C,Q,hc,hq,hq',hd,hv⟩ := marginal_filter (second_psd μ _) hb p.mark hp
  refine ⟨1-C,hv,?_⟩
  simp only [sub_mulVec,one_mulVec,sub_sub_cancel]
  apply recover hτ
  refine p.energy ha ht hc hq (by positivity) hd (by positivity) ?_ ?_
  · linarith [pow_le_one₀ hτ.le hl (n := 4)]
  · change _ ≤ 1 / cost m D τ
    field_simp
    linarith

lemma compress_empty [IsEmpty Y] (f : X → Y → ℝ) {r : ℝ} (hr : 0 ≤ r) (hτ : 0 ≤ τ) :
    Compressed μ f r τ := by
  refine ⟨Y,inferInstance,1,by simpa using hr,by simp,?_⟩
  simpa [rms,Law.E_const] using hτ

lemma Program.rank (p : Program U Y s f K e D m)
    (ha : Op A 1) (ht : Op (√(Fintype.card U : ℝ) • tilt A) 1)
    (hτ : 0 < τ) (hl : τ ≤ 1) :
    Compressed μ (observe A s f) (cost m D τ * Fintype.card Y / Fintype.card U) τ := by
  have hp := cost_pos (D := D) p.copies hτ
  have hu : 0 < (Fintype.card U : ℝ) := by exact_mod_cast p.mark
  cases isEmpty_or_nonempty Y
  · exact compress_empty _ (by positivity) hτ.le
  let N := cost m D τ * Fintype.card Y / (Fintype.card U : ℝ)
  have hn : 0 < N := by unfold N; positivity
  let R := Spectrum.make μ (observe A s f)
  let t := univ.filter fun i => N⁻¹ < R.mass i
  have hcard := R.card_le t hn (fun i hi => (mem_filter.mp hi).2.le) (p.bdd ha)
  let C := R.proj tᶜ
  have hc : Contractive C := contractive_of_projection (R.proj_symm _) (R.proj_square _)
  have hs : Spread μ (fun x => C *ᵥ observe A s f x) N⁻¹ := by
    apply R.proj_spread _ (by positivity)
    exact fun i hi => le_of_not_gt (fun h => mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _,h⟩))
  have hd := spread_iff.mp hs
  rw [second_map] at hd
  have hd' : Dom (C * second μ (observe A s f) * Cᵀ)
      (N⁻¹ • ((1 : Mat U) ⊗ₖ (1 : Mat Y))) := by
    rw [one_kronecker_one]
    convert hd using 1
    ext i j
    simp [Matrix.one_apply]
  have he := p.energy ha ht hc PosSemidef.one (by positivity) hd'
    (show 0 < τ^4/4 by positivity) (by linarith [pow_le_one₀ hτ.le hl (n := 4)])
  have hbound : N⁻¹ * ((1 : Mat Y).trace / Fintype.card U) ≤ 1 / cost m D τ := by
    rw [trace_one]
    unfold N
    field_simp
    exact le_rfl
  have herr := recover hτ (he hbound)
  refine ⟨t, inferInstance, R.basis t,hcard,?_,?_⟩
  · convert R.orth t using 1
    ext i j
    simp [Matrix.one_apply]
  unfold C at herr
  have he' : R.proj tᶜ = 1 - R.proj t := by
    convert R.proj_compl t using 1
    · congr 1
      ext
      simp
    · ext
      simp [Matrix.one_apply]
  rw [he'] at herr
  simp only [sub_mulVec,one_mulVec,R.proj_apply] at herr
  exact herr

end LogRank.TangentQuantum
