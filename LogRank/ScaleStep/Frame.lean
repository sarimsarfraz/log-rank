module
public import LogRank.ScaleNumbers.Ready

/-! The five logarithmic allowances and hypotheses for one dimension step. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleStep
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleTransfer ScaleCuts ScaleNumbers

variable {b : Step} {s : Stage} {G X V F H U R B P S d e t z a x y u v : ℝ}
  {n m p q : ℕ}

def slots (b : Step) : ℕ := 100*(b.m+b.p+2)^3

def unitCost (b : Step) := 100*(b.m+b.p+2:ℝ)*(b.s.M+b.B₁+1)

/-- G pays for factors independent of the current coefficient and slope.
X also pays for the coefficient. V is the logarithmic slope. F bounds raw
log norms. H controls the common size threshold. -/
structure Frame (b : Step) (G X V F H : ℝ) : Prop where
  reserves : Reserves b.s H
  gap : 0 < b.gap
  gap_le : b.gap ≤ 1/1000
  gap_inv : 1/b.gap ≤ H
  gap_cost : 1000000*H ≤ log b.s.K*b.gap
  rate : 1/10 ≤ b.rate
  rate_le : b.rate ≤ 1/5
  dimension : (b.n+10:ℝ)*(slots b) ≤ b.s.D
  main : logGain b.s ≤ G/1000
  many : (b.m:ℝ)*logGain b.s ≤ H
  low : 1000*(b.p+1:ℝ) ≤ G
  top : Major b.B₁ (G/1000)
  units : Major ((unitCost b)^(slots b)) (G/20)
  error : Major b.η⁻¹ (G/10)
  word : Major (wordLoss b.m b.B₁) (G/10)
  width : Major b.start.W H
  coeff : Major b.start.P (X/2)
  slope : Major b.start.S V
  vnn : 0 ≤ V
  amplification : 100*G ≤ X
  raw : 100*(slots b:ℝ)^2*(V+100*X) ≤ F
  threshold : 100*F ≤ H
  loss : 500 + 2*F*b.s.ξ + b.s.C*(b.s.D+slots b+slots b+1)/b.s.ξ ≤ G

/-- The output margins charged against the next tier. -/
structure Next (b : Step) (G X V : ℝ) : Prop where
  coeff : exp (50*G)*b.start.P ≤ b.finish.P
  slope : exp (V*(1+3/b.n)+100*X) ≤ b.finish.S
  width : exp (30*X)*b.start.W ≤ b.finish.W
  value : b.start.B+3+b.M*b.B₀ ≤ b.finish.B

lemma m_one (b : Step) : 1 ≤ b.m := by have := b.hn; have := b.hm; omega

lemma degree (b : Step) : (b.n+1)*(b.n+1) ≤ b.p := by
  unfold Step.p arity
  have hh := m_one b
  rw [← sq]
  exact (Nat.pow_le_pow_left (by omega : b.n+1 ≤ b.n+b.m) 2).trans (by omega)

lemma m_le (b : Step) : b.m ≤ b.p := by
  unfold Step.p arity
  exact (Nat.le_add_left b.m b.n).trans
    ((Nat.le_self_pow (by decide) (b.n+b.m) : b.n+b.m ≤ (b.n+b.m)^2).trans (by omega))

lemma p_one (b : Step) : 1 ≤ b.p := (m_one b).trans (m_le b)

lemma slots_bound (b : Step) : 10*(b.p+1) ≤ slots b := by
  unfold slots
  have hh : b.m+b.p+2 ≤ (b.m+b.p+2)^3 := Nat.le_self_pow (by decide) _
  omega

lemma slots_pos (b : Step) : 1 ≤ slots b := by have := slots_bound b; omega

lemma slots_real (b : Step) : 1 ≤ (slots b:ℝ) := by exact_mod_cast slots_pos b

lemma size_m (b : Step) : (b.m:ℝ) ≤ b.p := by exact_mod_cast m_le b

lemma size_n (b : Step) : (b.n:ℝ) ≤ b.p := by exact_mod_cast b.hm.trans (m_le b)

lemma size_p (b : Step) : (b.p:ℝ) ≤ slots b := by
  exact_mod_cast (by have := slots_bound b; omega : b.p ≤ slots b)

lemma t_bound (b : Step) : 1 ≤ b.t := one_le_pow₀ b.s.ht
lemma l_bound (b : Step) : 1 ≤ b.l := one_le_pow₀ b.s.ht
lemma d_bound (b : Step) : 1 ≤ b.d := one_le_mul_of_one_le_of_one_le b.start.hW (l_bound b)
lemma e_bound (b : Step) : 1 ≤ b.e :=
  one_le_mul_of_one_le_of_one_le b.start.hW (one_le_pow₀ b.s.ht)
lemma z_bound (b : Step) : 1 ≤ b.z := one_le_pow₀ b.s.ht
lemma bound_one (b : Step) : 1 ≤ b.M := b.s.bound_ge

lemma first_value (b : Step) : 1 ≤ b.B₀ := by
  unfold Step.B₀
  exact le_add_of_nonneg_left (mul_nonneg (zero_le_one.trans (bound_one b))
    (zero_le_one.trans b.start.hB))

lemma high_value (b : Step) : b.B₀ ≤ b.B₁ := by
  have hx := first_value b
  have hy := bound_one b
  unfold Step.B₁
  nlinarith

end LogRank.ScaleStep
