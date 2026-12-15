module
public import LogRank.CubePower.Cut
public import LogRank.CubePower.Amplify

/-! Projecting the averaged operator and tracing one input. -/
@[expose] public section
noncomputable section
namespace LogRank.CubePower
open Entropy PowersEntropy SongZhang SongZhang.Gram Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq κ] in
lemma projected_image {B G : Mat ι} {P : Mat ι} {θ : ℝ}
    (hb : Contractive B) (hp : Pᵀ = P) (ht : 0 ≤ θ)
    (hg : Cut (Pᵀ * B * P) θ G) (w : ι → ℝ) :
    let v := (1-G) *ᵥ (P *ᵥ (B *ᵥ w))
    v ⬝ᵥ v ≤ θ * (w ⬝ᵥ w) := by
  have he (x : ι → ℝ) : ((B*P*(1-G)) *ᵥ x) ⬝ᵥ ((B*P*(1-G)) *ᵥ x) ≤ θ * (x ⬝ᵥ x) := by
    have hh := (effect_sq hb).compress (P*(1-G)) x
    rw [quad_compress,quad_gram,mulVec_mulVec,← Matrix.mul_assoc] at hh
    refine hh.trans ?_
    have hu := hg.low x
    rw [quad_smul,quad_one] at hu
    simpa only [transpose_mul,Matrix.mul_assoc] using hu
  have h := transpose_bound ht he w
  rwa [transpose_mul,transpose_mul,symm_of_psd hb.1,hp,hg.symm_low,← mulVec_mulVec,
    ← mulVec_mulVec] at h

omit [DecidableEq ι] [DecidableEq κ] in
lemma kron_pair (A : Mat ι) (B : Mat κ) (v : ι → ℝ) (w : κ → ℝ) :
    (A ⊗ₖ B) *ᵥ pairVec v w = pairVec (A *ᵥ v) (B *ᵥ w) := by
  funext x
  exact pair_dot_full (A.row x.1) v (B.row x.2) w

omit [DecidableEq ι] [Fintype ι] [Fintype κ] in
lemma kron_symm {L : Mat ι} (hl : Lᵀ = L) :
    (L ⊗ₖ (1 : Mat κ))ᵀ = L ⊗ₖ (1 : Mat κ) := by
  change Lᵀ ⊗ₖ (1 : Mat κ)ᵀ = _
  rw [hl,transpose_one]

omit [DecidableEq ι] in
lemma kron_idem {L : Mat ι} (hl : L * L = L) :
    (L ⊗ₖ (1 : Mat κ)) * (L ⊗ₖ 1) = L ⊗ₖ 1 := by rw [← mul_kronecker_mul,hl,one_mul]

lemma kron_append (L : Mat ι) (w : κ → ℝ) :
    (L ⊗ₖ (1 : Mat κ)) * appendVec (ι := ι) w = appendVec w * L := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec,← mulVec_mulVec,appendVec_mul,kron_pair,one_mulVec,appendVec_mul]

lemma fixRight_kron (L : Mat ι) (B : Mat (ι × κ)) (w : κ → ℝ) :
    fixRight ((L ⊗ₖ 1)ᵀ * B * (L ⊗ₖ 1)) w = Lᵀ * fixRight B w * L := by
  trans ((L ⊗ₖ (1 : Mat κ)) * appendVec (ι := ι) w)ᵀ * B * ((L ⊗ₖ (1 : Mat κ)) * appendVec (ι := ι) w)
  · simp only [fixRight,transpose_mul,Matrix.mul_assoc]
  rw [kron_append]
  simp only [fixRight,transpose_mul,Matrix.mul_assoc]

lemma restricted_trace {L : Mat ι} (hl : Lᵀ = L) (hi : L*L=L)
    {F : Mat ι} (hf : F.PosSemidef) : (Lᵀ * F * L).trace ≤ F.trace := by
  have ht := (Dom.of_psd (contractive_of_projection hl hi).2).pair hf
  rw [trace_mul_cycle,hl,hi]
  rwa [one_mul] at ht

lemma projected_trace {L : Mat ι} {B G : Mat (ι × κ)} {θ : ℝ}
    (hb : Contractive B) (hl : Lᵀ = L) (hi : L*L=L)
    (hg : Cut ((L ⊗ₖ 1)ᵀ * B * (L ⊗ₖ 1)) θ G) {w : κ → ℝ} (hw : w ⬝ᵥ w = 1) :
    θ * (fixRight G w).trace ≤ (fixRight B w).trace := by
  have ht := (hg.high.compress (appendVec w)).trace_le
  rw [Matrix.mul_smul,Matrix.smul_mul,trace_smul,smul_eq_mul,← fixRight,← fixRight,
    fixRight_kron] at ht
  exact ht.trans (restricted_trace hl hi (hb.fixRight hw).1)

end LogRank.CubePower
