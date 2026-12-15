module

public import LogRank.ScaleAlgebra.Normalize

/-!
# A continuous regularized response and its fixed-point estimate
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

open scoped ComplexOrder

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [Nonempty I] [Nonempty J] {c : ℝ} {X A : Mat I} {Y : Mat J} {R : Mat (I × J)}

lemma pd_norm_pos (ha : A.PosDef) : 0 < fnorm A := fnorm_pos.mpr ha.isUnit.ne_zero

/-- Add a positive identity term of Frobenius norm c. -/
def offset (I : Type) [Fintype I] [DecidableEq I] (c : ℝ) : Mat I :=
  (c / fnorm (1 : Mat I)) • (1 : Mat I)

lemma offset_pd (hc : 0 < c) : (offset I c).PosDef :=
  PosDef.one.smul (div_pos hc (pd_norm_pos PosDef.one))

lemma offset_norm (hc : 0 < c) : fnorm (offset I c) = c := by
  have h : 0 < fnorm (1 : Mat I) := pd_norm_pos PosDef.one
  rw [offset,fnorm_scale,abs_of_pos (by positivity),div_mul_cancel₀ _ h.ne']

def normalized (A : Mat I) : Mat I := (fnorm A)⁻¹ • A

def step (c : ℝ) (A : Mat I) : Mat I := normalized (offset I c + A)

lemma offset_add_pd (hc : 0 < c) (ha : A.PosSemidef) : (offset I c + A).PosDef :=
  (offset_pd hc).add_posSemidef ha

lemma step_pd (hc : 0 < c) (ha : A.PosSemidef) : (step c A).PosDef := by
  have ht := offset_add_pd hc ha
  exact ht.smul (inv_pos.mpr (pd_norm_pos ht))

lemma step_ball (hc : 0 < c) (ha : A.PosSemidef) : step c A ∈ coneBall I :=
  cone_normalize (offset_add_pd hc ha).posSemidef (pd_norm_pos (offset_add_pd hc ha))

lemma step_eq (hc : 0 < c) (ha : A.PosSemidef) :
    offset I c + A = fnorm (offset I c + A) • step c A := by
  rw [step,normalized,smul_smul,mul_inv_cancel₀ (pd_norm_pos (offset_add_pd hc ha)).ne',
    one_smul]

lemma step_pair (hc : 0 < c) (ha : A.PosSemidef) :
    ip (step c A) (offset I c + A) = fnorm (offset I c + A) := by
  rw [step,normalized,ip_smul,fnorm_ip_self,sq,
    inv_mul_cancel_left₀ (pd_norm_pos (offset_add_pd hc ha)).ne']

omit [DecidableEq I] [Nonempty I] in
lemma ip_add_right (X A B : Mat I) : ip X (A + B) = ip X A + ip X B := by
  rw [ip,ip,ip,Matrix.mul_add,trace_add]

lemma response_bound (hc : 0 < c) (ha : A.PosSemidef) (hx : X = step c A)
    (h : ip X A ≤ c) {U : Mat I} (hu : U.PosSemidef) : ip U A ≤ 2 * c * ip U X := by
  have he : fnorm (offset I c + A) ≤ 2*c := by
    have ht := (le_abs_self _).trans (ip_bound X (offset I c))
    rw [offset_norm hc] at ht
    have hh : fnorm X ≤ 1 := hx.symm ▸ (step_ball hc ha).2
    rw [← step_pair hc ha,← hx,ip_add_right,two_mul]
    exact add_le_add (ht.trans (mul_le_of_le_one_left hc.le hh)) h
  calc
    _ ≤ ip U (offset I c + A) := by
      rw [ip_add_right]
      exact le_add_of_nonneg_left (ip_nonneg hu (offset_pd hc).posSemidef)
    _ = fnorm (offset I c + A) * ip U X := by
      rw [← ip_smul_right,hx,← step_eq hc ha]
    _ ≤ _ := mul_le_mul_of_nonneg_right he
      (ip_nonneg hu (by rw [hx]; exact (step_pd hc ha).posSemidef))

/-- At the fixed point, all pairs of positive tests are controlled. This
avoids selecting a maximizer continuously as the form varies. -/
theorem fixed_estimate (hc : 0 < c) (hr : R.PosSemidef) (hx : X.PosSemidef)
    (hy : Y.PosSemidef) (he : X = step c (response R Y))
    (hf : Y = step c (response (turn R) X)) (hp : probe R X Y ≤ c)
    {U : Mat I} {V : Mat J} (hu : U.PosSemidef) (hv : V.PosSemidef) :
    probe R U V ≤ 2 * c * fnorm U * fnorm V := by
  have hx' : X.PosDef := he.symm ▸ step_pd hc (response_psd hr hy)
  have hy' : Y.PosDef := hf.symm ▸ step_pd hc (response_psd (turn_psd hr) hx)
  refine compare_probe hr (by positivity) hx' hy' ?_ ?_ hu hv
  · intro A ha
    rw [probe_response]
    exact response_bound hc (response_psd hr hy) he (by rwa [← probe_response]) ha
  intro B hb
  rw [probe_response_right]
  exact response_bound hc (response_psd (turn_psd hr) hx) hf
    (by rwa [← probe_response_right]) hb

end LogRank.ScaleAlgebra
