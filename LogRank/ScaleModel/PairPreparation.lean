module
public import LogRank.ScaleModel.Response

/-! A choice of law controlling all centered projections of a two-field expression. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate


open ScaleCuts
variable {X V U H : Type} [Fintype X] [Fintype V] [Fintype U] [Fintype H]
  {μ : Law X} {P K C D R t δ ε : ℝ} {L L' : ℕ}

def PairPreparation (X U H V : Type) [Fintype X] [Fintype U] [Fintype H] [Fintype V]
    (K t P δ : ℝ) : Prop :=
  ∀ (μ : Law X) (s : X → U → ℂ), CBdd μ s 1 →
    ∃ ν, Shift μ ν (K^(base/64)) ∧
      PairError ν (fun x => encode (s x)) (RealSpace H) V t P δ

def finalRate := base / 256

lemma pair_preparation (hreg : Regularization L') (hrel : Relative C L)
    (hK : 2 ≤ K) (hD : 1 ≤ D) (hR : 4 ≤ R) (he : 0 < ε) (he' : ε ≤ 1)
    (hg : 192/finalRate ≤ log K)
    (hl : (2+log 3+log (2*D)+1/(base/64-finalRate))^L' ≤ log K)
    (hl' : (2+D+1/finalRate+log (2*R/ε))^L ≤ log K)
    (hdU : (Fintype.card (RealSpace U):ℝ)+1 ≤ K^D)
    (hdH : (Fintype.card (RealSpace H):ℝ) ≤ K^D)
    (hdV : (Fintype.card V:ℝ) ≤ K^D)
    (ht : 0 < t) (hp : 4*P ≤ R) (hd : 0 ≤ δ)
    (hsmall : (multiplier C D finalRate)^2 *
      ((4*K^(-finalRate/6))^2 * t⁻¹ * (Fintype.card V * R^2)) + ε^2 ≤ δ^2) :
    PairPreparation X U H V K t P δ := by
  intro μ s hs
  have h0 : 0 < finalRate := by norm_num [finalRate, base]
  obtain ⟨ν,hn,hc,hs'⟩ := regularize_centered (s := base/64) hreg hK hD h0
    (by norm_num [finalRate,base]) (by norm_num [base]) hg hl hdU hs.encode
  exact ⟨ν,hn,pair_error hrel hK hD hR h0 (by norm_num [finalRate,base]) he he' hl'
    (by linarith only [hdU]) hdH hdV (hs.encode.shift hn) hc hs' (sq_nonneg _)
    ht hp hd hsmall⟩

lemma pairing_error {f g z : X → V → ℝ} (hz : Bdd μ z 1)
    (h : μ.E (fun x => vnorm (f x - g x)) ≤ δ) :
    |μ.E (fun x => z x ⬝ᵥ f x) - μ.E (fun x => z x ⬝ᵥ g x)| ≤ δ := by
  rw [← Law.E_sub]
  simp only [← dotProduct_sub]
  exact (E_abs_dot hz).trans h

lemma pairing_error_of_bdd {f g z : X → V → ℝ} (hz : Bdd μ z 1)
    (h : Bdd μ (fun x => f x - g x) δ) :
    |μ.E (fun x => z x ⬝ᵥ f x) - μ.E (fun x => z x ⬝ᵥ g x)| ≤ δ :=
  pairing_error hz (μ.E_le_of_forall_le h)

lemma keep_correlation {z f : X → V → ℝ} (hd : 0 < δ) (hp : 0 < P)
    (hz : Bdd μ z 1) (hf : Bdd μ f P) (hlo : 8*δ ≤ μ.E (fun x => z x ⬝ᵥ f x)) :
    ∃ ν : Law X, Shift μ ν (log (P/(4*δ))) ∧ ∀ x, 0 < ν x → 4*δ ≤ z x ⬝ᵥ f x := by
  apply Shift.of_gap μ _ (by positivity) hp (by linarith only [hlo])
  intro x hx
  exact (le_abs_self _).trans ((hz.dot hf x hx).trans (by linarith only [hd]))

end LogRank.ScaleModel
