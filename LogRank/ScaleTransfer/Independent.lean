module

public import LogRank.ScaleTransfer.ScoredInformation

/-!
# Product of the two marginal experiments

Outside the exceptional set of pairs, the product filter makes the
observed part small. The unused positions have bounded norm on every
supported label.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open CubePower

variable {H G I J X : Type} [Fintype H] [Fintype G] [Fintype I] [Fintype J]
  [Fintype X] {μ : Law X} {a : Signal μ H} {d : Signal μ G}
  {W : J → Type} [∀ j, Fintype (W j)] {N : Gauge (∀ i, W i)}
  {A : I → Matrix (∀ i, W i) H ℝ} {Y : Gauge G}
  {C : Matrix (∀ i, W i) (H × G) ℝ} {Q : Set (G → ℝ)}
  {F M R δ : ℝ} {b ℓ g g' s t : ℕ}
  {V : Mat (Fin b → ∀ i, W i)} {O : Mat (Fin ℓ → ∀ i, W i)}

def Pass (N : Gauge (∀ i, W i)) (C : Matrix (∀ i, W i) (H × G) ℝ) (δ : ℝ)
    (x : H → ℝ) (y : G → ℝ) :=
  Tests N (lift (C *ᵥ prodVec x y)) δ

def failure (μ : Law X) (N : Gauge (∀ i, W i)) (C : Matrix (∀ i, W i) (H × G) ℝ)
    (δ : ℝ) (a : X → H → ℝ) (d : X → G → ℝ) :=
  μ.E fun y => μ.prob fun x => ¬ Pass N C δ (a x) (d y)

lemma filtered_norm (L : Gauge (Fin b → H)) (hb : 0 < b)
    (hcard : (Fintype.card L.J:ℝ)*512 ≤ 4^b)
    {v : H → ℝ} (hv : vnorm v = 1)
    (hl : ∀ j, cnorm (opC (L.B j) (pw b (lift v))) ≤ 1) (k : ℕ) :
    vnorm (filteredR L k v) ≤ 2 :=
  le_of_sq_le_sq ((filtered_real L hb hcard hv hl k).trans (by norm_num)) (by norm_num)

lemma filtered_pair_bound
    (h : DivisionFit F M R b ℓ g g' s t) (hm : MapBounds A Y C R)
    (hi : (Fintype.card I:ℝ)*512 ≤ 4^b) (hj : (Fintype.card Y.J:ℝ)*512 ≤ 4^b)
    (hv : ProductFilter N M b V)
    {x x' : H → ℝ} {y y' : G → ℝ}
    (hx : Scored N A Y C F Q x y') (hy : Scored N A Y C F Q x' y) :
    vnorm (filteredPair (firstList A V F) (observations Y b) (s+ℓ) (t+ℓ) x y) ≤ 4 := by
  have h₁ := filtered_norm (firstList A V F) h.step hi hx.left
    (first_small hv h.slack_ge h.op h.size hm.first hx.left.le hx.tests) (s+ℓ)
  have h₂ := filtered_norm (observations Y b) h.step hj hy.right
    (second_small Y hy.adm b) (t+ℓ)
  rw [filteredPair,vnorm_prod]
  exact (mul_le_mul h₁ h₂ (vnorm_nn _) (by norm_num)).trans (by norm_num)

lemma pair_expectation_bound {f : X → X → ℝ} {E : X → X → Prop} {u r : ℝ}
    (hu : 0 ≤ u) (h : ∀ x, 0 < μ x → ∀ y, 0 < μ y → f x y ≤ if E x y then r else u) :
    μ.E (fun y => μ.E (fun x => f x y)) ≤ u + r * μ.E (fun y => μ.prob fun x => E x y) := by
  rw [← Law.E_mul_left,← μ.E_const u,← Law.E_add]
  refine μ.E_mono fun y hy => ?_
  rw [Law.prob_E,← Law.E_mul_left,← μ.E_const u,← Law.E_add]
  refine μ.E_mono fun x hx => (h x hx y hy).trans ?_
  split
  · rw [mul_one]; exact le_add_of_nonneg_left hu
  rw [mul_zero,add_zero]

theorem independent_bound (h : DivisionFit F M R b ℓ g g' s t) (hm : MapBounds A Y C R)
    (hi : (Fintype.card I:ℝ)*512 ≤ 4^b) (hj : (Fintype.card Y.J:ℝ)*512 ≤ 4^b)
    (hv : ProductFilter N M b V) (ho : ProductFilter N M ℓ O)
    (ha : ∀ x, 0 < μ x → Scored N A Y C F Q (a.v x) (d.v x))
    (hδ : 0 < δ) (hr : R ≤ 64*δ*(M-1)) :
    μ.E (fun y => μ.E (fun x =>
      vnorm (observable (firstList A V F) (observations Y b) C O (s+ℓ) (t+ℓ)
        (a.v x) (d.v y))^2)) ≤ 16*(1024*δ)^(2*ℓ) +
          16*R^(2*ℓ) * failure μ N C δ a.v d.v := by
  unfold failure
  refine pair_expectation_bound (by positivity) ?_
  intro x hx y hy
  let z := C *ᵥ prodVec (a.v x) (d.v y)
  have hn : vnorm z ≤ R := by
    refine (hm.output _).trans ?_
    rw [vnorm_prod,(ha _ hx).left,(ha _ hy).right,one_mul,mul_one]
  have hf := filtered_pair_bound h hm hi hj hv (ha _ hx) (ha _ hy)
  rw [observable,vnorm_prod,mul_comm,mul_pow]
  have hq := pow_le_pow_left₀ (vnorm_nn _) hf 2
  norm_num only [Nat.ofNat_pos,show (4:ℝ)^2 = 16 by norm_num] at hq
  split
  · rw [Nat.mul_comm,pow_mul]
    refine mul_le_mul hq (pow_le_pow_left₀ (vnorm_nn _) ?_ _) (sq_nonneg _) (by norm_num)
    exact (show vnorm (O *ᵥ powR ℓ z) ≤ vnorm (powR ℓ z) from
      sqrt_le_sqrt (ho.small _)).trans ((vnorm_pow _ _).le.trans (pow_le_pow_left₀
        (vnorm_nn _) hn _))
  next hgood =>
    rw [Nat.mul_comm,pow_mul]
    exact mul_le_mul hq (pow_le_pow_left₀ (vnorm_nn _) (ho.threshold hδ (hn.trans hr)
      (not_not.mp hgood)) _) (sq_nonneg _) (by norm_num)

end LogRank.ScaleTransfer.Coord
