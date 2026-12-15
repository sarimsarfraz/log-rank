module

public import LogRank.ScaleTransfer.Common

/-!
# The transfer step after local selection

The logarithm of the price-list count is included in the polynomial
budget. The second-input dimension grows by only a factor of two
and one scalar.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {T u q i h : ℕ} {F R B K D f : ℝ}
  {H G I J X : Type} [Fintype H] [Fintype G] [Fintype I] [Fintype J]
  [Fintype X] {μ : Law X} {p : X → H → ℝ} {y : X → G → ℝ}
  {W : J → Type} [∀ j, Fintype (W j)] {N : Gauge (∀ i, W i)}
  {A : I → Matrix (∀ i, W i) H ℝ} {Y : Gauge G}
  {C : Matrix (∀ i, W i) (H × G) ℝ}

omit [Fintype G] in
lemma Budget.price_cost (b : Budget T q i (Fintype.card Y.J) h F R B)
    (hK : 2 ≤ K) (hf : 0 < f) (ht : (T:ℝ)^128 ≤ K^(f/32)) :
    10*log (Fintype.card (Fin ⌈4*R^2⌉₊ → Option Y.J)) ≤ K^f := by
  have h₂ : 2 ≤ (T:ℝ) := by linarith only [b.scale]
  have h₁ : 1 ≤ K := by linarith only [hK]
  have hR := Fits.small h₂ (zero_le_one.trans b.op) b.op_le
  have h₄ := Fits.small h₂ (by norm_num : (0:ℝ)≤4) (by linarith only [b.scale])
  have h₁₀ := Fits.small h₂ (by norm_num : (0:ℝ)≤10) (by linarith only [b.scale])
  have hj : Fits (T:ℝ) (log ((Fintype.card Y.J:ℝ)+1)) 1 := Fits.small h₂
    (log_nonneg (by simp))
    ((log_le_log (by positivity) (by linarith : (Fintype.card Y.J:ℝ)+1 ≤
      2+Fintype.card Y.J)).trans b.second)
  rw [Fintype.card_fun,Fintype.card_option,Fintype.card_fin]
  push_cast
  rw [log_pow]
  exact ((h₁₀.mul (((h₄.mul (hR.pow 2)).ceil).mul hj)).upper (by decide)).trans
    (ht.trans (rpow_le_rpow_of_exponent_le h₁ (by linarith)))

lemma extended_size (hK : 2 ≤ K) (hD : 1 ≤ D)
    (hH : (Fintype.card H:ℝ) ≤ K^(10*(D+1)))
    (hG : (Fintype.card G:ℝ) ≤ K^(10*(D+1))) :
    (Fintype.card H:ℝ) * Fintype.card (Extended G) ≤ K^(100*(D+1)) := by
  have hk : 0 < K := by linarith
  have h₁ : 1 ≤ K := by linarith
  have hh : 1 ≤ K^(10*(D+1)) := one_le_rpow h₁ (by linarith)
  have hg : (Fintype.card (Extended G):ℝ) ≤ K^(10*(D+1))*K^2 := by
    simp only [Extended,Fintype.card_sum,Fintype.card_unit,Nat.cast_add,Nat.cast_one]
    have hk' : 4 ≤ K^2 := by nlinarith
    linarith only [hG,hh,mul_le_mul_of_nonneg_left hk' (zero_le_one.trans hh)]
  refine (mul_le_mul hH hg (by positivity) (by positivity)).trans ?_
  rw [← mul_assoc,← rpow_add hk,← Real.rpow_two K,← Real.rpow_add hk]
  exact rpow_le_rpow_of_exponent_le h₁ (by linarith)

theorem selected_escape (hK : 2 ≤ K) (hD : 1 ≤ D) (hf : 0 < f)
    (hu : F^2 ≤ (2:ℝ)^u)
    (ht : (T:ℝ)^128 ≤ K^(f/32))
    (hH : (Fintype.card H:ℝ) ≤ K^(10*(D+1)))
    (hG : (Fintype.card G:ℝ) ≤ K^(10*(D+1)))
    (b : Budget T (Fintype.card J) (Fintype.card I) (Fintype.card Y.J) (Fintype.card N.J)
      F R (rate u D f))
    (hm : MapBounds A Y C R) (hN : ∀ j, Bound (N.B j) R)
    (ha : ∀ x, 0 < μ x → Chosen N A Y C F (p x) (y x)) :
    exp (-(K^f/2)) < failure μ N C (precision (rate u D f)) p y := by
  let n := ⌈4*R^2⌉₊
  let P := fun (t : Fin n → Option Y.J) x =>
    Scored N A (moreGauge Y) (moreC C) F (extGraph (priceMap Y t)) (p x)
      (point (priceMap Y t) (y x))
  obtain ⟨t,ν,hν,hs⟩ := common_event (μ := μ) (P := P)
    (fun x hx => Chosen.score b.op hm (Nat.le_ceil _) (ha x hx))
  have he := division_escape hK hD hf hu ht (extended_size hK hD hH hG) b
    (hm.more (zero_le_one.trans b.op)) hN (μ := ν) (p := p)
    (y := fun x => point (priceMap Y t) (y x)) hs
  have hh := he.trans_le (failure_bound (priceMap Y t) hν (precision_pos _).le)
  have hp := b.price_cost (Y := Y) hK hf ht
  by_contra! hfail
  have hh' := hh.trans_le (mul_le_mul_of_nonneg_left hfail (exp_pos _).le)
  rw [← exp_add,exp_lt_exp] at hh'
  have hk : 0 < K := by linarith only [hK]
  unfold n at hh'
  linarith only [hh',hp,rpow_pos_of_pos hk f]

#print axioms selected_escape

end LogRank.ScaleTransfer.Coord
