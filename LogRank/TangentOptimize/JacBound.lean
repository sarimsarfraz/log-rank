module
public import LogRank.TangentOptimize.Weak
public import LogRank.TangentOptimize.Loss

/-! Aggregating two derivative terms while the frozen linear term commutes exactly. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


variable {W : Matrix (X × U) X ℝ} {p : Signal μ S} {v : Signal μ U}
  {K D e b m T ε C : ℝ} {L : ℕ}
  (t : Estimates v p W K D e b m T ε C L)
include t


lemma weak_jac {Q : Matrix Y (V × V) ℝ} {A : ℝ} (F : Matrix Y V ℝ)
    (hV : (Fintype.card V : ℝ) ≤ K^D) (hY : (Fintype.card Y : ℝ) ≤ K^D)
    (hUV : (Fintype.card (U × V) : ℝ) ≤ K^(2*D))
    (hQ : Op Q A) {f : X → V → ℝ} {H : ℝ} (hH : 0 < H)
    (hf : Bdd μ f H) (hnf : Named μ p.v (normalized H f) b)
    {h : X → Y → ℝ} (hh : Bdd μ h 1) (hnh : Named μ p.v h b)
    {z : X → U × V → ℝ} {ζ B : ℝ} (hζ : 0 ≤ ζ) (hz : Almost μ z T ζ)
    (hB : rms μ z ≤ B) (he : 0 ≤ error C D e b m ε) :
    |pair μ z (defect W (fun x => jac Q F (f x)) h)| ≤
      2*H*(error C D e b m ε * A * B + ζ * (2*raw b m*A)) := by
  have h₁ := weak_frozen t hV hY hV hUV hQ (normalize_bdd hH hf) hnf hh hnh hζ hz
  have h₂ := weak_frozen t hV hY hV hUV (reverse_op hQ) (normalize_bdd hH hf) hnf hh hnh hζ hz
  rw [defect_jac W F Q f hH,pair_add,pair_smul,pair_smul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos hH,two_mul,add_mul]
  have hw := mul_le_mul_of_nonneg_left hB (mul_nonneg he hQ.nn)
  exact add_le_add
    (mul_le_mul_of_nonneg_left (h₁.trans (add_le_add hw le_rfl)) hH.le)
    (mul_le_mul_of_nonneg_left (h₂.trans (add_le_add hw le_rfl)) hH.le)

end LogRank.TangentOptimize
