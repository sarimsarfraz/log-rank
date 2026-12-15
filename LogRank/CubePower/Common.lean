module
public import LogRank.CubePower.Direction

/-! Reliability of the amplified measurement on a repeated common program. -/
@[expose] public section
noncomputable section
namespace LogRank.CubePower
open Entropy PowersEntropy SongZhang SongZhang.Gram Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {n : ℕ} {Q : Mat (ι × κ)} {L : Mat ι} {G : Mat (ι × (Fin n → κ))}
  {v : κ → ℝ} {f : ι → ℝ}

def lifted (L : Mat ι) (n : ℕ) (Q : Mat (ι × κ)) : Mat (ι × (Fin n → κ)) :=
  let P := L ⊗ₖ (1 : Mat (Fin n → κ))
  Pᵀ * amplify n Q * P

lemma lifted_pos (hn : 0 < n) (hq : Contractive Q) :
    (lifted L n Q).PosSemidef := psd_compress (amplify_effect hn hq).1 _

lemma amplified_loss (hn : 0 < n) (hq : Contractive Q)
    (hl : Lᵀ = L) (hi : L * L = L)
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
  have hp : Small P := small_of_projection (kron_symm hl) (kron_idem hi)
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

lemma amplified_success {τ : ℝ} (ht : 0 < τ) (hn : 0 < n) (hn' : 64 ≤ (n:ℝ)*τ^2)
    (hq : Contractive Q) (hl : Lᵀ = L) (hi : L * L = L)
    (hg : Cut (lifted L n Q) (n:ℝ)⁻¹ G)
    (hv : v ⬝ᵥ v = 1) (hf : f ⬝ᵥ f ≤ 1)
    (hy : τ^2/4 ≤ (L *ᵥ (fixRight Q v *ᵥ f)) ⬝ᵥ (L *ᵥ (fixRight Q v *ᵥ f))) :
    3/4 ≤ quad G (pairVec (direction (L *ᵥ (fixRight Q v *ᵥ f))) (copiesVec (Fin n) v)) := by
  let y := L *ᵥ (fixRight Q v *ᵥ f)
  have hp : 0 < y ⬝ᵥ y := lt_of_lt_of_le (by positivity) hy
  have hh := amplified_loss hn hq hl hi hg hv hf
  rw [quad_sub,quad_one,pair_dot,copies_unit v hv,mul_one,← fixRight_quad] at hh
  rw [← fixRight_quad]
  apply le_of_mul_le_mul_left _ hp
  rw [direction_quad hp]
  have hu : 4/(n:ℝ) ≤ τ^2/16 := by
    rw [div_le_iff₀ (by positivity : 0 < (n:ℝ))]
    linarith
  unfold y
  linarith

lemma amplified_trace (hn : 0 < n) (hq : Contractive Q)
    (hl : Lᵀ = L) (hi : L * L = L)
    (hg : Cut (lifted L n Q) (n:ℝ)⁻¹ G)
    (hv : v ⬝ᵥ v = 1) :
    (fixRight G (copiesVec (Fin n) v)).trace ≤ n * (fixRight Q v).trace := by
  have h := projected_trace (amplify_effect hn hq) hl hi hg (copies_unit v hv)
  rw [amplify_eq hn hv] at h
  exact (inv_mul_le_iff₀ (by positivity : 0 < (n:ℝ))).mp h

end LogRank.CubePower
