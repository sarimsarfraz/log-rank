module
public import LogRank.TangentCoarse.Group

/-!
# Degrees, arities and tolerances for the repeated search
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open TangentOptimize TangentArity

/-- The four inputs to the search have independent threshold exponents. -/
structure Tools where
  B : ℕ
  H : ℕ
  A : ℕ
  N : ℕ
  G : ℕ
  C : ℝ
  L : ℕ
  hB : 1 ≤ B
  hA : 1 ≤ A
  hC : 1 ≤ C
  inverse : SmallInverse B H A
  optimize : Optimize N
  prepare : Prepare N
  reg : Regularization G
  tangent : Tangent C L

/-- The parameters held fixed through one search. -/
structure Plan (_t : Tools) where
  K : ℝ
  D : ℝ
  σ : ℝ
  δ : ℝ
  m₀ : ℕ
  hk : 2 ≤ K
  hd : 2 ≤ D
  hσ : 0 < σ
  hσ' : σ ≤ 1/(10^4*((levels D:ℝ)+1))
  hδ : 0 < δ
  hδ' : δ ≤ 1/4
  hm : 1 ≤ m₀

def copiesAt (m : ℕ) := ⌈(m:ℝ)^(1.02:ℝ)⌉₊

def advance (A m j : ℕ) := m^(j^(A+16))

namespace Plan
variable {t : Tools} (p : Plan t)

def J := ⌈ratio p.D ^ t.B⌉₊
def Q (m : ℕ) := 2*⌈(copiesAt m:ℝ)^(ratio p.D ^ t.B)⌉₊
def price (m : ℕ) (j : Index p.J) := (m:ℝ)^(j.val.val^(t.A+4))
def width (m : ℕ) (d : ℝ) (j : Index p.J) :=
  d^(1/(j.val.val:ℝ))*p.price m j
def companion (m : ℕ) (d : ℝ) (j : Index p.J) := d*p.width m d j
def coeff (m : ℕ) (j : Index p.J) := p.price m j ^ 6
def markDim (m : ℕ) (d : ℝ) (j : Index p.J) := p.price m j ^ 2 * p.width m d j
def capExp (_p : Plan t) := (t.B+4)*(t.A+20)
def cap := (p.m₀:ℝ)^(ratio p.D ^ p.capExp)
def G₀ := growth t.C (5*p.D) rate
def s := ((10^6*p.G₀)^4)⁻¹
def β := (p.cap^100)⁻¹
def penalty₀ := penalty p.J p.cap p.s
def R := rangeCost p.J p.cap p.s
def marg := p.s^2/(100*(p.J:ℝ)^2*p.penalty₀^4)
def rounds := ⌈p.cap^2⌉₊ + 1

lemma k1 : 1 ≤ p.K := by linarith only [p.hk]
lemma k0 : 0 < p.K := zero_lt_one.trans_le p.k1
lemma d1 : 1 ≤ p.D := by linarith only [p.hd]
lemma d0 : 0 < p.D := zero_lt_one.trans_le p.d1
lemma m1 : 1 ≤ (p.m₀:ℝ) := by exact_mod_cast p.hm
lemma ratio_two : 2 ≤ ratio p.D := le_add_of_nonneg_right (div_nonneg p.d0.le
  (by norm_num [rate]))
lemma ratio_one : 1 ≤ ratio p.D := by linarith only [p.ratio_two]
lemma arity : 2 ≤ p.J := by
  have hh : (2:ℝ) ≤ (p.J:ℝ) :=
    p.ratio_two.trans ((le_self_pow₀ p.ratio_one (Nat.ne_of_gt t.hB)).trans (Nat.le_ceil _))
  exact_mod_cast hh

lemma jle {j : ℕ} (hj : (j:ℝ) ≤ (2+p.D/rate)^t.B) : j ≤ p.J :=
  Nat.cast_le (α := ℝ) |>.mp (hj.trans (Nat.le_ceil _))

lemma cap_one : 1 ≤ p.cap := one_le_rpow p.m1 (pow_nonneg (by linarith only [p.ratio_one]) _)
lemma cap_pos : 0 < p.cap := zero_lt_one.trans_le p.cap_one

lemma price_ge {m : ℕ} (hm : 1 ≤ m) (j : Index p.J) : 1 ≤ p.price m j :=
  one_le_pow₀ (by exact_mod_cast hm : 1 ≤ (m:ℝ))

lemma coeff_ge {m : ℕ} (hm : 1 ≤ m) (j : Index p.J) : 1 ≤ p.coeff m j :=
  one_le_pow₀ (p.price_ge hm j)

lemma coeff_mono {m : ℕ} (hm : 1 ≤ m) : Monotone (p.coeff m) := by
  intro j l hj
  have hh : j.val.val ≤ l.val.val := hj
  exact pow_le_pow_left₀ (zero_le_one.trans (p.price_ge hm j))
    (pow_le_pow_right₀ (by exact_mod_cast hm : 1 ≤ (m:ℝ))
      (Nat.pow_le_pow_left hh _)) 6

lemma g_one : 1 ≤ p.G₀ := by
  have hc := t.hC
  have hd := p.d0
  unfold G₀ growth rate
  exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_exp_iff.mpr (by positivity))

lemma score_pos : 0 < p.s := by
  have hg := zero_lt_one.trans_le p.g_one
  unfold s
  positivity

lemma β_pos : 0 < p.β := by
  have hm := p.cap_pos
  unfold β
  positivity

lemma score_size : p.s ≤ 1/4 := by
  rw [s,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by
    exact le_trans (by norm_num : (4:ℝ) ≤ 10^6)
      ((le_mul_of_one_le_right (by norm_num) p.g_one).trans
        (le_self_pow₀ (by linarith only [p.g_one]) (by decide))))

lemma close : √(8*p.s) ≤ 1/100 := by
  have hs : p.s ≤ 1/10^6 := by
    rw [s,← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      ((le_mul_of_one_le_right (by norm_num) p.g_one).trans
        (le_self_pow₀ (by linarith only [p.g_one]) (by decide)))
  exact sqrt_le_iff.mpr ⟨by norm_num,by linarith only [hs]⟩

/-- The quantitative conditions for a single residual loop. -/
structure Loop (p : Plan t) (m : ℕ) : Prop where
  slack : Slack p.K p.σ
  degree : 1 ≤ m
  reg : (2+log 3+log (2*p.D)+1/p.σ)^t.G ≤ log p.K
  powers : regSize p.D (p.Q m) p.σ ^ t.G ≤ log p.K
  qsmall : (p.Q m:ℝ)*tiny p.K p.σ ≤ 1
  lower : (2+p.D/rate+log (2+log p.K))^t.H ≤ log (copiesAt m:ℝ)
  upper : (2+p.D/rate+log (copiesAt m:ℝ))^t.H ≤ log p.K
  ticket : ∀ j : Index p.J, 3*(copiesAt m:ℝ)^(j.val.val^t.A) ≤ p.price m j
  price_le : ∀ j : Index p.J, p.price m j ≤ p.cap
  cost : 32*(p.rounds:ℝ)*tiny p.K p.σ ≤ 1

end Plan
end LogRank.TangentCoarse

