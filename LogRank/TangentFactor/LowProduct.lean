module
public import LogRank.TangentFactor.Bands
public import LogRank.ScaleModel.MeanPower

/-!
# Decay of the product of low components
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Prune
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel CubePower
open scoped Classical Matrix Kronecker ComplexOrder

variable {X U : Type} [Fintype X] [Fintype U] {j : ℕ} {W : Fin j → Type}
    [∀ i, Fintype (W i)] {F : Matrix (∀ i, W i) U ℝ}
    {δ ω C K D ε e : ℝ} {μ : Law X} {b : ∀ i, X → W i → ℝ} {L : ℕ}

lemma pi_card {I : Fin j → Type} [∀ i, Fintype (I i)] (hk : 0 ≤ K)
    (hc : ∀ i, (Fintype.card (I i):ℝ) ≤ K^D) :
    (Fintype.card (∀ i, I i):ℝ) ≤ K^(D*j) := by
  rw [Fintype.card_pi,Nat.cast_prod,rpow_mul_natCast hk]
  exact (prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => hc i)).trans_eq
    (by rw [prod_const,card_univ,Fintype.card_fin])

lemma low_product (q : ∀ i, Thin (face F i) δ)
    (c : ∀ i, Bands μ ((q i).image (b i)) ω)
    (hm : Multi C L) (hk : 2 ≤ K) (hd : 1 ≤ D*j) (he : 0 < e) (he' : e ≤ 1)
    (hε : 0 < ε) (hε' : ε ≤ 1) (hw : 0 ≤ ω)
    (hl : (2+D*j+(j:ℝ)+1/e+log (2/ε))^L ≤ log K)
    (hF : Small F) (hb : ∀ i, Bdd μ (b i) 1)
    (hc : ∀ i, (Fintype.card (q i).Z:ℝ) ≤ K^D)
    (hs : ∀ i, Scalar μ K e ((q i).image (b i))) :
    μ.E (fun x => vnorm (Fᵀ *ᵥ product (fun i => (q i).weak (c i) x))^2) ≤
      2*(multiplier C (D*j) e)^(2*j) * ω^j * Fintype.card U + 2*ε^2 := by
  let A := tensorMap (fun i => (q i).A)
  have hop : Op A 1 := by
    simpa only [prod_const_one] using (Op.product (a := fun _ => 1) (fun i => (q i).op))
  have hp := product_image (μ := μ) (u := fun x i => (q i).low (c i) x) (a := fun _ => ω)
    hm hk hd he he' hε hε' (by simpa only [Fintype.card_fin] using hl)
    (pi_card (by linarith : 0 ≤ K) hc)
    (fun x hx i => (q i).low_bound (c i) (hb i) x hx)
    (fun i => (c i).bound.scalar (hs i)) (fun _ => hw) (fun i => (c i).spread)
    ((Op.of_small hF).transpose.on_right hop)
  simpa only [A,← mulVec_mulVec,tensorMap_apply,Thin.weak,Fintype.card_fin,
    prod_const,card_univ,one_pow,mul_one] using hp

end LogRank.TangentArity.Prune

