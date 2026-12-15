module

public import LogRank.TangentAlgebra.Average

/-!
# A dual witness for the one-sided homogeneous pairing
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentAlgebra
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

open ScaleModel

variable {a : ℕ} {W V Y : Type} [Fintype W] [Fintype V] [Fintype Y] [DecidableEq V]
  {M η z : ℝ} {μ : Law Y} {s : Y → V → ℝ}
  {D : Family (Fin a) W} {X G : Matrix (Fin a → W) V ℝ}
  {L : Matrix Y (V × V) ℝ}

lemma size_sqrt (a : ℕ) (hM : 1 ≤ M) : √M ≤ size a M :=
  (show √M ≤ M from sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩).trans
    ((base_factor _ hM).trans (size_base _ _))

lemma Certificate.average [DecidableEq W] (ha : 1 ≤ a) (hM : 1 ≤ M)
    (h : Certificate (TangentAlgebra.scale a M) D G)
    (hx : 0 < fnorm X) (hs : SymmetricRows X) (hz : 0 < z)
    (he : X * thetaRoot μ s = z • (whole (TangentAlgebra.scale a M) D * G))
    (hη : fnorm X^2 * η ≤ z^2 / (size a M)^100)
    (hl : Op L (√M)) (ht : fnorm (doubleSample μ s - L * (thetaRoot μ s ⊗ₖ thetaRoot μ s)) ≤ η) :
    1/(32 * base a M) ≤
      ip (merge W a a * liftPair (whole (TangentAlgebra.scale a M) D * G) L)
        (push (appendEquiv W a a) * liftPair G L) := by
  let n := TangentAlgebra.scale a M
  let R := whole n D
  have hq := size_large ha M
  have hd := h.profile.adm
  have hg := h.operator (Fintype.card_fin a)
  have h₁ := size_sqrt a hM
  have hf : SymmetricRows (R*G) :=
    SymmetricRows.unscale hz.ne' (he ▸ hs.right (thetaRoot μ s))
  let C := liftPair (R*G) L
  let B := liftPair G L
  let g := fun σ => ip C (rotate (shuffle W σ) B)
  have hc : ParallelRows C := parallel_input hf L
  have hb : ParallelRows B := parallel_input h.sym L
  let d := 1/(size a M)^5 + 4/(base a M)^8
  have h₂ : ∀ σ, -d ≤ g σ := by
    intro σ
    obtain ⟨S,hs⟩ := to_exchange hc hb σ
    have hw := h.cut_loss (Fintype.card_fin a) hM hl S
    obtain ⟨T,_,hu⟩ := sample_approx hq h₁ hx hg hz he h.normal (free_psd n hd S)
      (uncrossed_dom n hd S) hη hl ht
    have hv := (sample_exchange T μ s S).trans (hu (shuffle W (exchange S)))
    change _ ≤ ip C (rotate (shuffle W σ) B)
    rw [hs]
    have hb' := hv.trans (add_le_add hw (le_refl _))
    change 0 ≤ ip C (rotate (shuffle W (exchange S)) B) + 4 / base a M ^ 8 +
      1 / size a M ^ 5 at hb'
    unfold d
    linarith only [hb']
  have h₃ : ∀ p, 1/16 ≤ g (parallel p) + d := by
    intro p
    unfold g d
    rw [hb p,← add_assoc]
    have hf' := identity_lower hq h₁ hx hg hz he h.normal (whole_pd n hd).posSemidef hη hl ht
    exact hf'.trans (le_add_of_nonneg_right (by unfold base; positivity))
  have hp : (2:ℝ)^(Fintype.card (Fin a) + Fintype.card (Fin a)) ≤ base a M := by
    rw [Fintype.card_fin]
    exact pow_le_pow_right₀ (by norm_num)
      ((show a+a ≤ (a+1)^2 by nlinarith).trans (scale_lower _ _))
  rw [merge_average]
  apply le_trans _ (average_parallel hp g h₂ h₃)
  have hd' : d ≤ 1 / (32 * base a M) := average_loss ha M
  have he' : 1 / (16 * base a M) = 2 * (1 / (32 * base a M)) := by
    rw [div_mul_eq_div_div,div_mul_eq_div_div]
    ring
  rw [he']
  linarith

omit [DecidableEq V] in
lemma Certificate.dual_bound [DecidableEq W] (hM : 1 ≤ M)
    (h : Certificate (TangentAlgebra.scale a M) D G) (hl : Op L (√M)) :
    Op (push (appendEquiv W a a) * liftPair G L) ((size a M)^41) := by
  have hg := h.operator (Fintype.card_fin a)
  have ho := (Op.push (appendEquiv W a a).injective).on_left ((hg.kron hg).comp hl.transpose)
  apply ho.mono
  rw [← sq,← pow_mul,show 20*2 = 40 by rfl,pow_succ]
  exact mul_le_mul_of_nonneg_left (size_sqrt _ hM) (by have := size_positive a M; positivity)

theorem Certificate.scaled_bound [DecidableEq W] (ha : 1 ≤ a) (hM : 1 ≤ M)
    (h : Certificate (TangentAlgebra.scale a M) D G)
    (hx : 0 < fnorm X) (hs : SymmetricRows X) (hz : 0 < z)
    (he : X * thetaRoot μ s = z • (whole (TangentAlgebra.scale a M) D * G))
    (hη : fnorm X^2 * η ≤ z^2 / (size a M)^100)
    (hl : Op L (√M)) (ht : fnorm (doubleSample μ s - L * (thetaRoot μ s ⊗ₖ thetaRoot μ s)) ≤ η) :
    z^2 / (32 * base a M) ≤
      size a M ^ 41 * nuclear (merge W a a * liftPair (X * thetaRoot μ s) L) := by
  have hb := op_dual (h.dual_bound hM hl) (pow_pos (size_positive _ _) _)
    (merge W a a * liftPair (X * thetaRoot μ s) L)
  apply le_trans _ hb
  rw [ip_comm,he,liftPair_scale,Matrix.mul_smul,ip_smul,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (h.average ha hM hx hs hz he hη hl ht) (sq_nonneg _)

end LogRank.TangentAlgebra

