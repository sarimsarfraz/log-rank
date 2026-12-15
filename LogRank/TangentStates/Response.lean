module
public import LogRank.TangentStates.Clip
public import LogRank.CubeJets.Kron

/-! Amplification after changing the reference by a positive contraction. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {n : ℕ} {Q : Mat (ι × κ)} {L : Mat ι} {G : Mat (ι × (Fin n → κ))}
  {v : κ → ℝ} {f : ι → ℝ}

lemma response_loss (hn : 0 < n) (hq : Contractive Q)
    (hl : Lᵀ = L) (hi : Contractive L)
    (hg : Cut (lifted L n Q) (n:ℝ)⁻¹ G)
    (hv : v ⬝ᵥ v = 1) (hf : f ⬝ᵥ f ≤ 1) :
    quad (1-G) (pairVec (L *ᵥ (fixRight Q v *ᵥ f)) (copiesVec (Fin n) v)) ≤ 4/n := by
  let c := copiesVec (Fin n) v
  let u := pairVec f c
  let B := amplify n Q
  let P := L ⊗ₖ (1 : Mat (Fin n → κ))
  let R := 1-G
  let y := pairVec (L *ᵥ (fixRight Q v *ᵥ f)) c
  have ht : u ⬝ᵥ u ≤ 1 := by
    rw [show u = pairVec f c from rfl,pair_dot,show c ⬝ᵥ c = 1 from copies_unit v hv,mul_one]
    exact hf
  have h₁ : (R *ᵥ (P *ᵥ (B *ᵥ u))) ⬝ᵥ (R *ᵥ (P *ᵥ (B *ᵥ u))) ≤ (n:ℝ)⁻¹ :=
    (projected_image (amplify_effect hn hq) (kron_symm hl) (by positivity) hg u).trans
      (mul_le_of_le_one_right (by positivity) ht)
  have hr : Small R := effect_norm hg.effect_low
  have hp : Small P := CubeJets.small_kron (effect_norm hi) (by intro v; rw [one_mulVec])
  have h₂ : (R *ᵥ (P *ᵥ noise n Q f v)) ⬝ᵥ (R *ᵥ (P *ᵥ noise n Q f v)) ≤ 1/n :=
    (hr _).trans ((hp _).trans ((noise_bound hn hq hv f).trans
      (div_le_div_of_nonneg_right hf (Nat.cast_nonneg _))))
  have he : y = (P *ᵥ (B *ᵥ u)) - (P *ᵥ noise n Q f v) := by
    unfold noise
    rw [mulVec_sub]
    change y = (P *ᵥ (B *ᵥ u)) - (P *ᵥ (B *ᵥ u) - P *ᵥ pairVec (fixRight Q v *ᵥ f) c)
    rw [sub_sub_cancel]
    unfold P y
    rw [kron_pair,one_mulVec]
  change quad R y ≤ _
  rw [← project_norm hg.symm_low hg.idem_low,he,mulVec_sub]
  refine (dot_sub_bound _ _).trans ?_
  rw [div_eq_mul_inv] at h₂ ⊢
  unfold R at h₁ h₂
  linarith only [h₁,h₂]

lemma response_success {τ : ℝ} (ht : 0 < τ) (hn : 0 < n) (hn' : 64 ≤ (n:ℝ)*τ^2)
    (hq : Contractive Q) (hl : Lᵀ = L) (hi : Contractive L)
    (hg : Cut (lifted L n Q) (n:ℝ)⁻¹ G)
    (hv : v ⬝ᵥ v = 1) (hf : f ⬝ᵥ f ≤ 1)
    (hy : τ^2/4 ≤ (L *ᵥ (fixRight Q v *ᵥ f)) ⬝ᵥ (L *ᵥ (fixRight Q v *ᵥ f))) :
    3/4 ≤ quad G (pairVec (direction (L *ᵥ (fixRight Q v *ᵥ f))) (copiesVec (Fin n) v)) := by
  let y := L *ᵥ (fixRight Q v *ᵥ f)
  have hp : 0 < y ⬝ᵥ y := lt_of_lt_of_le (by positivity) hy
  have hh := response_loss hn hq hl hi hg hv hf
  rw [quad_sub,quad_one,pair_dot,copies_unit v hv,mul_one,← fixRight_quad] at hh
  rw [← fixRight_quad]
  apply le_of_mul_le_mul_left _ hp
  rw [direction_quad hp]
  have hu : 4/(n:ℝ) ≤ τ^2/16 := by
    rw [div_le_iff₀ (by positivity : 0 < (n:ℝ))]
    linarith
  unfold y
  linarith

lemma retain {τ : ℝ} {f g : ι → ℝ} {W : Mat ι}
    (ht : 0 < τ) (hf : f ⬝ᵥ f ≤ 1) (hg : g ⬝ᵥ g ≤ 1) (h : τ ≤ f ⬝ᵥ g)
    (hs : Wᵀ = W) (hi : Contractive W) (hw : quad W f ≤ τ^2/4) :
    τ^2/4 ≤ ((1-W) *ᵥ g) ⬝ᵥ ((1-W) *ᵥ g) := by
  have hb := (dot_cs (W *ᵥ f) g).trans (mul_le_of_le_one_right (dot_nn _) hg)
  rw [← quad_gram] at hb
  have hb := hb.trans (effect_sq hi f)
  have ha : τ/2 ≤ f ⬝ᵥ ((1-W) *ᵥ g) := by
    rw [sub_mulVec,one_mulVec,dotProduct_sub,mv_dot W,hs]
    nlinarith
  simpa only [div_pow,show (2:ℝ)^2 = 4 from by norm_num] using
    response_lower (half_pos ht).le hf ha

lemma reference_cost (hn : 0 < n) (hq : Contractive Q)
    {A : Mat ι} (ha : A.PosSemidef) (hs : Lᵀ = L) (hl : Dom (L * A * L) A)
    (hg : Cut (lifted L n Q) (n:ℝ)⁻¹ G) (hv : v ⬝ᵥ v = 1) :
    (fixRight G (copiesVec (Fin n) v) * A).trace ≤ n * (fixRight Q v * A).trace := by
  have ht := (hg.high.compress (appendVec (ι := ι) (copiesVec (Fin n) v))).pair ha
  rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,trace_smul,smul_eq_mul,← fixRight,
    ← fixRight,lifted,fixRight_kron,amplify_eq hn hv,hs] at ht
  apply (inv_mul_le_iff₀ (by positivity : (0:ℝ) < n)).mp
  refine ht.trans ?_
  have hu := hl.pair (hq.fixRight hv).1
  rw [trace_mul_comm A] at hu
  convert hu using 1
  rw [Matrix.mul_assoc _ L A,trace_mul_comm (L * fixRight Q v),← Matrix.mul_assoc]

end LogRank.TangentStates
