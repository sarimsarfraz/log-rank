module
public import LogRank.CubePower.Project

/-! Normalization and removal of a subspace of small input mass. -/
@[expose] public section
noncomputable section
namespace LogRank.CubePower
open Entropy PowersEntropy SongZhang SongZhang.Gram Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


variable {ι κ : Type} [Fintype ι] [Fintype κ]

def direction (v : ι → ℝ) := (√(v ⬝ᵥ v))⁻¹ • v

lemma direction_unit {v : ι → ℝ} (hv : 0 < v ⬝ᵥ v) : direction v ⬝ᵥ direction v = 1 := by
  rw [direction,dot_scale,inv_pow,sq_sqrt hv.le,inv_mul_cancel₀ hv.ne']

lemma direction_quad {v : ι → ℝ} (hv : 0 < v ⬝ᵥ v) (F : Mat ι) :
    (v ⬝ᵥ v) * quad F (direction v) = quad F v := by
  rw [direction,quad_scale,inv_pow,sq_sqrt hv.le,mul_inv_cancel_left₀ hv.ne']

variable [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq κ] in
lemma direction_trace {v : κ → ℝ} (hv : 0 < v ⬝ᵥ v) (Q : Mat (ι × κ)) :
    (v ⬝ᵥ v) * (fixRight Q (direction v)).trace = (fixRight Q v).trace := by
  rw [fixRight_trace,fixRight_trace]
  exact direction_quad hv _

lemma direction_raises {v : κ → ℝ} {f : ι → ℝ} {Q : Mat (ι × κ)}
    (h : Contractive Q) (hv : 0 < v ⬝ᵥ v) (hv' : v ⬝ᵥ v ≤ 1) :
    quad Q (pairVec f v) ≤ quad Q (pairVec f (direction v)) := by
  rw [← fixLeft_quad,← direction_quad hv (fixLeft Q f),fixLeft_quad]
  exact mul_le_of_le_one_left (quad_nonneg h.1 _) hv'

omit [DecidableEq ι] [DecidableEq κ] in
lemma response_lower {τ : ℝ} {f g : ι → ℝ} (ht : 0 ≤ τ) (hf : f ⬝ᵥ f ≤ 1)
    (h : τ ≤ f ⬝ᵥ g) : τ^2 ≤ g ⬝ᵥ g :=
  (pow_le_pow_left₀ ht h 2).trans ((dot_cs f g).trans (mul_le_of_le_one_left (dot_nn _) hf))

lemma remove_low_mass {τ : ℝ} {f g : ι → ℝ} {W : Mat ι}
    (ht : 0 < τ) (hf : f ⬝ᵥ f ≤ 1) (hg : g ⬝ᵥ g ≤ 1) (h : τ ≤ f ⬝ᵥ g)
    (hs : Wᵀ = W) (hi : W*W=W) (hw : quad W f ≤ τ^2/4) :
    τ^2/4 ≤ ((1-W) *ᵥ g) ⬝ᵥ ((1-W) *ᵥ g) := by
  have hb := (dot_cs (W *ᵥ f) g).trans (mul_le_of_le_one_right (dot_nn _) hg)
  rw [project_norm hs hi] at hb
  have ha : τ/2 ≤ f ⬝ᵥ ((1-W) *ᵥ g) := by
    rw [sub_mulVec,one_mulVec,dotProduct_sub,mv_dot W,hs]
    nlinarith
  simpa only [div_pow,show (2:ℝ)^2 = 4 from by norm_num] using
    response_lower (half_pos ht).le hf ha

omit [DecidableEq ι] in
lemma direction_rare {τ ε : ℝ} {g : ι → ℝ} {L F : Mat ι}
    (hg : 0 < g ⬝ᵥ g) (hg' : g ⬝ᵥ g ≤ 1) (hf : F.PosSemidef) (he : 0 < ε)
    (hy : τ^2/4 ≤ (L *ᵥ g) ⬝ᵥ (L *ᵥ g))
    (hp : 0 < (L *ᵥ g) ⬝ᵥ (L *ᵥ g))
    (hr : ε < quad F (direction (L *ᵥ g))) :
    ε * (τ^2/4) ≤ quad (Lᵀ * F * L) (direction g) := by
  have hh := mul_le_mul hy hr.le he.le hp.le
  rw [direction_quad hp,mul_comm _ ε] at hh
  rw [← quad_compress,← direction_quad hg] at hh
  exact hh.trans (mul_le_of_le_one_left (quad_nonneg (psd_compress hf L) _) hg')

end LogRank.CubePower
