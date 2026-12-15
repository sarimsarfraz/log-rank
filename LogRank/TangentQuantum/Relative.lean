module
public import LogRank.TangentQuantum.Pairing

/-! Relative growth from the compressed self-pairing, allowing an approximation error. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

variable [DecidableEq V] [DecidableEq S] {t : Signal μ V} {s : Signal μ S}
  {u : Signal μ U} {J : Matrix (U × S) V ℝ} {d M b : ℝ} (B : Bands t s d M)


lemma rms_reconstruct (C : Mat Y) (f : X → Y → ℝ) {D ε : ℝ} (hD : 0 ≤ D) (he : 0 ≤ ε)
    (hap : rms μ (fun x => f x - C *ᵥ f x) ≤ ε)
    (hpair : |μ.E (fun x => (C *ᵥ f x) ⬝ᵥ f x)| ≤ D * rms μ f) :
    rms μ f ≤ D + ε := by
  rcases (rms_nn μ f).eq_or_lt with hz | hp
  · exact hz.symm.le.trans (add_nonneg hD he)
  apply le_of_mul_le_mul_right _ hp
  have hh := (rms_cs μ (fun x => f x - C *ᵥ f x) f).trans
    (mul_le_mul_of_nonneg_right hap hp.le)
  simp only [sub_dotProduct,Law.E_sub,← rms_dot] at hh
  linarith only [(le_abs_self _).trans hh,(le_abs_self _).trans hpair]

variable {R G q c ε : ℝ} {A : Matrix (U × Y) E ℝ}

lemma Bands.pair_bound (hA : Controlled μ (pencil u A d) R G q)
    (w : X → E → ℝ) {g : X → Y → ℝ} (hg : Tracks t s g c) :
    |μ.E (fun x => (A *ᵥ w x) ⬝ᵥ TangentQuantum.action (B.operator u) g x)| ≤
      (1000*G*rms μ g + 1000*R*c*√q) * rms μ w := by
  rw [B.compressed_pairing, abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1000)]
  let F := pencil u A d
  have hh := B.weighted_bound hA.gain (fun z _ => cut_op hA.gain F z) w g
  have hr := B.weighted_cut hA w hg
  calc
    _ ≤ 1000 * (|B.weighted F w g - B.weighted (cut G F) w g| +
        |B.weighted (cut G F) w g|) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      convert abs_add_le (B.weighted F w g - B.weighted (cut G F) w g)
        (B.weighted (cut G F) w g) using 2
      rw [sub_add_cancel]
    _ ≤ 1000 * (R * rms μ w * (c * √q) + G * rms μ w * rms μ g) :=
      mul_le_mul_of_nonneg_left (add_le_add hr hh) (by norm_num)
    _ = _ := by ring

lemma Bands.relative_growth {C : Mat (U × Y)} (hC : Controlled μ (pencil u C d) R G q)
    {g : X → Y → ℝ} (hg : Tracks t s g c)
    (he : 0 ≤ ε)
    (hap : rms μ (fun x => TangentQuantum.action (B.operator u) g x -
        C *ᵥ TangentQuantum.action (B.operator u) g x) ≤ ε) :
    rms μ (TangentQuantum.action (B.operator u) g) ≤ 1000*G*rms μ g + 1000*R*c*√q + ε :=
  rms_reconstruct C _ (add_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hC.gain) (rms_nn _ _))
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC.nonneg) hg.nn) (Real.sqrt_nonneg _)))
    he hap (B.pair_bound hC _ hg)

end LogRank.TangentQuantum
