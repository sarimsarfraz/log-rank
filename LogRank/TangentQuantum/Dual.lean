module
public import LogRank.TangentQuantum.Good

/-! Commuting a compressed test through the tangent, with a single exceptional set. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


variable {p : Signal μ P} {m : ℕ} {a : X → V → ℝ} {h : X → Y → ℝ}
  {d M b G L R q : ℝ} {D : Matrix Y (V × Z) ℝ} {F : X → Matrix Z E ℝ}
  (B : modelData p m d M)

lemma rms_prefix (hu : Bdd μ a 1) (w : X → E → ℝ) :
    rms μ (fun x => prodVec (a x) (w x)) ≤ rms μ w := by
  apply Real.sqrt_le_sqrt
  apply μ.E_mono
  intro x hx
  refine pow_le_pow_left₀ (vnorm_nn _) ?_ _
  rw [vnorm_prod]
  exact mul_le_of_le_one_left (vnorm_nn _) (hu _ hx)

lemma rare_second (hu : Bdd μ a 1) (hh : Tracks (extra p (p.copies m)) (p.copies m) h (b^2))
    (hd : Op D L) (hf : Controlled μ F R G q) (w : X → E → ℝ) :
    |B.weighted (timesTest D F) (fun x => prodVec (a x) (w x)) h -
      B.weighted (timesTest D (cut G F)) (fun x => prodVec (a x) (w x)) h| ≤
      L*R*rms μ w*(b^2*√q) := by
  rw [B.weighted_diff]
  have hr := mul_nonneg hd.nn hf.nonneg
  refine (B.weighted_rare hr ?_ ?_ hf.tail _ hh).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (rms_prefix hu w) hr) (by positivity))
  · intro z hz
    by_cases hz' : Op (F z) G
    · simp only [timesTest,cut,hz',ite_true,sub_self]
      exact (Op.zero _ _).mono hr
    · simpa only [timesTest,cut,hz',ite_false,Matrix.kronecker_zero,Matrix.mul_zero,sub_zero]
        using timesTest_op hd (hf.large z hz)
  · intro z _ hz
    simp only [timesTest,cut,not_not.mp hz,ite_true,sub_self]

lemma discrepancy_bound (hm : 1 ≤ m) (hb : 1 ≤ b)
    (h0 : Named μ p.v (fun _ (_ : Unit) => 1) b)
    (ha : Named μ p.v a b) (hu : Bdd μ a 1)
    (hh : Named μ p.v h b) (hv : Bdd μ h 1)
    (hd : Op D L) (hf : Controlled μ F R G q) (w : X → E → ℝ) :
    |discrepancy B F w D a h| ≤
      (2*G*b/√(m:ℝ) + R*b^2*(1+√(Fintype.card Y : ℝ))*√q)*L*rms μ w := by
  have h₁ := B.weighted_cut hf w (adjoint_track ha hh (p.copies m) hd)
  have h₂ := rare_second B hu (named_track hh h0 (p.copies m)) hd hf w
  have h₃ := good_discrepancy B hm hb hf.gain h0 ha hu hv hd (cut_op hf.gain F) w
  rw [discrepancy] at h₃ ⊢
  rw [abs_sub_comm] at h₂
  refine le_trans (abs_sub_le _ (B.weighted (cut G F) w (adjointField D a h)) _)
    (le_trans (add_le_add h₁ ((abs_sub_le _ _ _).trans (add_le_add h₃ h₂))) ?_)
  exact le_of_eq (by ring)

lemma dual_estimate (hm : 1 ≤ m) (hb : 1 ≤ b)
    (h0 : Named μ p.v (fun _ (_ : Unit) => 1) b)
    (ha : Named μ p.v a b) (hu : Bdd μ a 1)
    (hh : Named μ p.v h b) (hv : Bdd μ h 1)
    (hd : Op D L) {u : Signal μ U} {A : Matrix (U × Z) E ℝ}
    (hf : Controlled μ (pencil u A d) R G q) (w : X → E → ℝ) :
    |dualGap μ (B.operator u) D a h (fun x => A *ᵥ w x)| ≤
      (2000*G*b/√(m:ℝ) + 1000*R*b^2*(1+√(Fintype.card Y : ℝ))*√q)*L*rms μ w := by
  rw [dualGap,B.compressed_pairing,B.product_pairing,← mul_sub,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 1000)]
  refine (mul_le_mul_of_nonneg_left (discrepancy_bound B hm hb h0 ha hu hh hv hd hf w)
    (by norm_num : (0:ℝ) ≤ 1000)).trans_eq ?_
  ring

end LogRank.TangentQuantum
