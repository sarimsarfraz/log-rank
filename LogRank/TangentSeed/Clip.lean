module
public import LogRank.TangentSeed.Physical

/-! Clipping just the test once, uniformly over subsequent laws. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentSeed
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower ScaleNuclear CubeJets ScaleAlgebra TangentAlgebra
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleModel ScaleTransfer
variable {X U V W : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype W]
    [DecidableEq V] {μ ν ρ : Law X} {R ε : ℝ} {A C : Mat V} {Ω : State V}
    {Y : X → Matrix U V ℝ} {Z : X → Matrix W V ℝ}

structure Certificate (μ : Law X) (Z : X → Matrix W V ℝ) (Ω : State V)
    (R : ℝ) (C : Mat V) : Prop where
  effect : Contractive C
  control : Dom (physical μ (fun x => Z x * C)) (R^2 • Ω.A)
  loss : ((1-C) * Ω.A).trace ≤ 2/R^2

theorem certificate (hz : ∀ x, 0 < μ x → fnorm (Z x) ≤ 1)
    (Ω : State V) (hr : 0 < R) : ∃ C, Certificate μ Z Ω R C := by
  have hs : (physical μ Z).trace ≤ 1 := by
    rw [physical_trace]
    exact μ.E_le_of_forall_le fun x hx => (pow_le_pow_left₀ (fnorm_nn _) (hz x hx) 2).trans_eq
      (one_pow _)
  obtain ⟨C,hc⟩ := TangentStates.clip Ω.psd (physical_psd μ Z) hs (pow_pos hr 2)
  refine ⟨C,hc.effect,?_,hc.loss⟩
  rw [physical_mul,symm_of_psd hc.effect.1]
  exact hc.other

lemma Certificate.persist (h : Certificate μ Z Ω R C) (hz : Stable μ ν Z ε) :
    Controlled (weightedStack ν (fun x => Z x * C)) Ω R ε :=
  (hz.after (effect_norm h.effect)).control h.control

lemma Certificate.clip_loss (h : Certificate μ Z Ω R C) (hy : Dom (physical ρ Y) Ω.A)
    (hs : Stable ρ ν Y ε) :
    ν.E (fun x => fnorm (Y x * (1-C))^2) ≤ 2/R^2 + ε^2 := by
  have hc := TangentStates.complement h.effect
  refine (hs _ (effect_norm hc)).trans (add_le_add_left ?_ _)
  have hh := hy.pair (gram_psd (1-C))
  rw [trace_mul_comm,trace_mul_comm Ω.A] at hh
  have ht := (effect_sq hc).pair Ω.psd
  rw [physical_test,symm_of_psd hc.1]
  rw [symm_of_psd hc.1] at hh ht
  exact hh.trans (ht.trans h.loss)

lemma Certificate.bounded (h : Certificate μ Z Ω R C) (x : X) :
    fnorm (Z x * C) ≤ fnorm (Z x) := fnorm_small_right (effect_norm h.effect) _

end LogRank.TangentSeed
