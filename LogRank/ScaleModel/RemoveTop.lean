module
public import LogRank.ScaleModel.SteinStable
public import LogRank.ScaleModel.Difference

/-! Removing a low rank component from the residual at the comparison law. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker


open ScaleAffine ScaleTransfer ScaleCuts
variable {X Z U I J : Type} [Fintype X] [Fintype Z] [Fintype U]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {μ ν : Law X} {b : ReplaceData} {T : Tape X Z b.p} {C : Chart X Z b.p}
  {D : Scenario T C} {G R τ δ κ ε : ℝ}

def ReplaceData.robustRadius (b : ReplaceData) := b.s.K^(base/2)+b.s.K^(base/32)

lemma ReplaceData.selfShift (b : ReplaceData) (μ : Law X) : Shift μ μ b.robustRadius := by
  have := b.s.hk0
  exact (Shift.refl μ).mono (by unfold robustRadius; positivity)

namespace Scenario

def Untested (D : Scenario T C) (μ : Law X) :=
  b.a.Orthogonal μ D.r b.robustRadius b.ω

structure Light (D : Scenario T C) (μ : Law X) (G : ℝ) (z : X → C.H → ℝ) : Prop where
  orth : b.a.Orthogonal μ z b.robustRadius b.ω
  unit : Bdd μ z 1
  reads : D.Reads μ G z
  spread : Spread μ z b.t⁻¹
  loss : μ.E (fun x => vnorm (D.r x-z x)) ≤ √b.ω

namespace Prepared
variable (h : D.Prepared μ G) (q : b.Checks G R τ δ κ ε) (ho : D.Untested μ)
include h q ho

lemma projection_loss {A : Matrix C.H U ℝ} (hu : (Fintype.card U:ℝ) ≤ b.t) (ha : Op A 1) :
    μ.E (fun x => vnorm (D.r x-(1-A*Aᵀ) *ᵥ D.r x)) ≤ √b.ω := by
  let u := fun x => Aᵀ *ᵥ D.r x
  have hb : Bdd μ u 1 := h.valid.residual.transform ha.transpose
  have he := b.a.admit_linear ha hb q.hwidth (hu.trans q.last) (by rw [mul_one]; exact q.hpad) q.hslope
  have hi := ho μ (b.selfShift μ) _ ⟨he,hb.transform ha⟩
  apply E_root (sqrt_nonneg _)
  rw [sq_sqrt q.hω.le]
  refine le_trans (μ.E_mono fun x hx => ?_) ((le_abs_self _).trans hi)
  rw [sub_mulVec,one_mulVec,sub_sub_cancel,← mulVec_mulVec,mv_dot A]
  have hd := ha.apply (u x)
  rw [one_mul] at hd
  exact (pow_le_pow_left₀ (vnorm_nn _) hd 2).trans (vnorm_sq _).le

lemma light : ∃ z, D.Light μ G z := by
  obtain ⟨U,fu,A,hu,ha,hb,hs⟩ := spectral_split μ D.r h.valid.residual
    (zero_lt_one.trans_le (q.hl.trans q.ht))
  exact ⟨_,Allowance.Orthogonal.map ho hb,h.valid.residual.transform hb,
    (residualRead q D μ).contract hb,hs,h.projection_loss q ho hu ha⟩

end Prepared
end Scenario
end LogRank.ScaleModel
