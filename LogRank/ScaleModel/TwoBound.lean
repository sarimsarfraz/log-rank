module
public import LogRank.ScaleModel.Reduced

/-! Products containing two diffuse fields and the corresponding covariance estimate. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker


open ScaleTransfer ScaleCuts
variable {X Z V I : Type} [Fintype X] [Fintype Z] [Fintype V]
  [Fintype I] [DecidableEq I] {μ : Law X} {K C D r R A δ ε σ : ℝ} {L : ℕ}

omit [Fintype Z] in
lemma product_add {𝕜 : Type} [CommSemiring 𝕜] (u v : I → Z → 𝕜) :
    product (fun i => u i + v i) =
      ∑ s : Finset I, product (fun i => if i ∈ s then u i else v i) := by
  funext x
  simp only [product, Pi.add_apply,Finset.sum_apply]
  rw [Finset.prod_add (fun i => u i (x i)) (fun i => v i (x i)),powerset_univ]
  refine sum_congr rfl fun s _ => ?_
  conv_rhs => rw [← prod_sdiff (subset_univ s), mul_comm]
  congr 1
  · exact prod_congr rfl fun i hi => by rw [ite_eq_left hi]
  · exact prod_congr rfl fun i hi => by rw [ite_eq_right (mem_sdiff.mp hi).2]

lemma unit_spread {u : X → Z → ℝ} (hu : Bdd μ u 1) : Spread μ u 1 := by
  simpa only [one_pow] using hu.spread

lemma Spread.contract {u : X → Z → ℝ} {A : Matrix V Z ℝ} (h : Spread μ u σ)
    (hs : 0 ≤ σ) (ha : Op A 1) : Spread μ (fun x => A *ᵥ u x) σ := by
  simpa only [one_pow,mul_one] using h.map hs ha

def TwoBound (μ : Law X) (I Z V : Type) [Fintype I] [DecidableEq I] [Fintype Z] [Fintype V]
    (K r A R δ : ℝ) : Prop :=
  ∀ (f : I → X → Z → ℝ), (∀ i, Bdd μ (f i) 1) → (∀ i, Scalar μ K r (f i)) →
    ∀ (i j : I) (a b : ℝ), i ≠ j → 0 ≤ a → 0 ≤ b → a*b ≤ A →
    Spread μ (f i) a → Spread μ (f j) b →
    ∀ B : Matrix V (I → Z) ℝ, Op B R →
      μ.E (fun x => vnorm (B *ᵥ product (fun i => f i x))) ≤ δ

lemma two_bound (hm : Multi C L) (hK : 2 ≤ K) (hD : 1 ≤ D) (hr : 0 < r)
    (hr' : r ≤ 1) (he : 0 < ε) (he' : ε ≤ 1)
    (hlarge : (2+D+Fintype.card I+1/r+log (2/ε))^L ≤ log K)
    (hZ : (Fintype.card (I → Z):ℝ) ≤ K^D) (hd : 0 ≤ δ)
    (hsmall : (2*(multiplier C D r)^(2*Fintype.card I)*A*Fintype.card V+2*ε^2)*R^2 ≤ δ^2) :
    TwoBound μ I Z V K r A R δ := by
  intro f hf hs i j a b hne ha hb hab hi hj B hB
  let g := fun k => (if k=i then a else 1)*(if k=j then b else 1)
  have hn (k : I) : 0 ≤ g k := by unfold g; split_ifs <;> positivity
  have hg (k : I) : Spread μ (f k) (g k) := by
    by_cases hx : k=i
    · subst k
      simpa only [g,ite_true,ite_eq_right hne,mul_one] using hi
    by_cases hy : k=j
    · subst k
      simpa only [g,ite_true,ite_eq_right hx,one_mul] using hj
    simpa only [g,ite_eq_right hx,ite_eq_right hy,one_mul] using unit_spread (hf k)
  have hp : ∏ k, g k = a*b := by
    unfold g
    rw [prod_mul_distrib,Fintype.prod_ite_eq' i (fun _ => a),Fintype.prod_ite_eq' j (fun _ => b)]
  have hh := product_image (U := fun _ : I => Z) (u := fun x k => f k x) (a := g)
    hm hK hD hr hr' he he' hlarge hZ (fun x hx k => hf k x hx) hs hn hg hB
  rw [hp] at hh
  apply E_root hd
  refine hh.trans (le_trans ?_ hsmall)
  have : 0 ≤ multiplier C D r := (exp_pos _).le
  gcongr

end LogRank.ScaleModel
