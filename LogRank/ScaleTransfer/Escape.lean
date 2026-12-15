module

public import LogRank.ScaleTransfer.Budget

/-! Information forces a nonnegligible failure in the independent experiment. -/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open CubePower

variable {T m u q i j h : ℕ} {F R B K D f : ℝ}

def rate (u : ℕ) (D f : ℝ) : ℝ := 10^6*(2+u:ℝ)*(D+1)/f

lemma Budget.rare_cost (b : Budget T q i j h F R B)
    (hK : 2 ≤ K) (ht : (T:ℝ)^128 ≤ K^(f/32))
    (hm : (m:ℝ) ≤ 2*K^(f/16)) :
    rarity B R m ≤ K^f / 10 := by
  have hT : 2 ≤ (T:ℝ) := by linarith only [b.scale]
  have hp : 1 ≤ (T:ℝ) := by linarith only [hT]
  have ht1 : (T:ℝ) ≤ K^(f/32) :=
    ((Fits.self hT).upper (by decide : 1 ≤ 128)).trans ht
  have ht4 : (T:ℝ)^4 ≤ K^(f/32) :=
    (pow_le_pow_right₀ hp (by decide : 4 ≤ 128)).trans ht
  have hA := Fits.small hT b.rate b.rate_le
  have hR := Fits.small hT (zero_le_one.trans b.op) b.op_le
  have hC := Fits.small hT (by norm_num : 0 ≤ (10:ℝ)^6)
    ((by norm_num : (10:ℝ)^6 ≤ 10^100).trans b.large_real)
  have he : 10^6*(B+R+1) ≤ K^(f/32) :=
    ((hC.mul ((hA.add hR).add (Fits.one hT))).upper (by decide)).trans ht4
  have hk : 0 < K := by linarith only [hK]
  let x := K^(f/32)
  have hx : 20 ≤ x := (by linarith only [b.scale] : 20 ≤ (T:ℝ)).trans ht1
  have h1 : 1 ≤ x := by linarith only [hx]
  have h2 : K^(f/16) = x^2 := by
    unfold x
    rw [← rpow_mul_natCast hk.le]
    congr 1
    push_cast
    ring
  have h3 : K^f = x^32 := by
    unfold x
    rw [← rpow_mul_natCast hk.le]
    congr 1
    push_cast
    ring
  unfold rarity
  refine (mul_le_mul he hm (by positivity) (by positivity)).trans ?_
  rw [h2,h3]
  change x*(2*x^2) ≤ x^32/10
  have hh : 20 ≤ x^29 :=
    hx.trans ((pow_one _).symm.le.trans (pow_le_pow_right₀ h1 (by decide)))
  linarith only [mul_le_mul_of_nonneg_left hh (pow_nonneg (zero_le_one.trans h1) 3)]

variable {H G I J X : Type} [Fintype H] [Fintype G] [Fintype I] [Fintype J]
  [Fintype X] {μ : Law X} {p : X → H → ℝ} {y : X → G → ℝ}
  {W : J → Type} [∀ j, Fintype (W j)] {N : Gauge (∀ i, W i)}
  {A : I → Matrix (∀ i, W i) H ℝ} {Y : Gauge G}
  {C : Matrix (∀ i, W i) (H × G) ℝ} {Q : Set (G → ℝ)}

theorem division_escape (hK : 2 ≤ K) (hD : 1 ≤ D) (hf : 0 < f)
    (hu : F^2 ≤ (2:ℝ)^u)
    (ht : (T:ℝ)^128 ≤ K^(f/32))
    (hdim : (Fintype.card H:ℝ) * Fintype.card G ≤ K^(100*(D+1)))
    (b : Budget T (Fintype.card J) (Fintype.card I) (Fintype.card Y.J) (Fintype.card N.J)
      F R (rate u D f))
    (hm : MapBounds A Y C R) (hN : ∀ j, Bound (N.B j) R)
    (ha : ∀ x, 0 < μ x → Scored N A Y C F Q (p x) (y x)) :
    exp (-(K^f/10)) < failure μ N C (precision (rate u D f)) p y := by
  let a : Signal μ H := ⟨p,fun x hx => by rw [← vnorm_sq,(ha x hx).left,one_pow]⟩
  let d : Signal μ G := ⟨y,fun x hx => by rw [← vnorm_sq,(ha x hx).right,one_pow]⟩
  obtain ⟨j,hj⟩ := Comparison.power_two_block a d u hK hD hf hdim
  let m : ℕ := 2^j
  obtain ⟨hlo,hhi,hinfo⟩ := hj
  have hl : T^128 ≤ m := by exact_mod_cast ht.trans hlo
  have hs := b.read_fit hu hl
  have h1 : 1 ≤ (T:ℝ) := by linarith only [b.scale]
  have hn : ∀ j, Bound (N.B j) ((T:ℝ)^5 - 1) := by
    intro j v
    refine (hN j v).trans (mul_le_mul_of_nonneg_right ?_ (vnorm_nn _))
    exact (one_mul R).symm.le.trans (b.product zero_le_one h1)
  by_contra! hfail
  have he := b.rare_cost hK ht hhi
  have h' := forced_information (a := a) (d := d) hs hm hn ha
    (hfail.trans (exp_le_exp.mpr (neg_le_neg he)))
  have hm' : spacing*(m/spacing) ≤ m := Nat.mul_div_le _ _
  have h2 : 2*(m/spacing) ≤ m :=
    (Nat.mul_le_mul_right _ (by norm_num [spacing] : 2 ≤ spacing)).trans hm'
  have h3 : 2*(m/spacing) ≤ 2^u*m :=
    h2.trans (Nat.le_mul_of_pos_left m (by positivity))
  rw [Nat.sub_add_cancel h3,Nat.sub_add_cancel h2] at h'
  exact h'.not_ge hinfo

#print axioms division_escape

end LogRank.ScaleTransfer.Coord
