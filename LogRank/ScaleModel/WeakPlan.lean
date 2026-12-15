module
public import LogRank.ScaleModel.Stage

/-! Explicit conditions for extracting an atom for the self correction. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate


open ScaleCuts

/-- The true discrepancy threshold is θ/4. The retained correlation is δ. -/
structure WeakPlan (s : Stage) (a : Allowance) (p : ℕ)
    (d e z P S B t R θ δ : ℝ) : Prop where
  hp : 1 ≤ p
  hd : 1 ≤ d
  he : 1 ≤ e
  hz : 1 ≤ z
  hP : 1 ≤ P
  hS : 1 ≤ S
  hB : 1 ≤ B
  ht : 0 < t
  hδ : 0 < δ
  hδ' : δ ≤ θ/4
  spread : t⁻¹ * s.T ≤ 1
  dimension : e * t⁻¹ ≤ s.T^2
  cover : s.CoverSize R
  cut : s.CutSize R (θ/4) p 1
  dimH : d^p*e ≤ s.K^s.D
  dimZ : d^p*z ≤ s.K^s.D
  raw : (P*S^p)*(P*S^p) ≤ R
  list : log (2+2^p * exp (s.K^s.a)) ≤ s.K^(10*s.a)
  pair : s.PairSize (d^p) e e t ((s.M*B)*(P*S^p*4)) R δ (δ/2)
  mean : (s.M*B)*(P*S^p*s.K^(-(base/128))) ≤ δ
  restrict : log ((s.M*B)*(P*S^p*2)/(4*δ)) + s.K^(base/64) ≤ s.K^(base/32)
  prec : 8*δ ≤ precision s.C s.D R s.ξ (θ/4) p 1
  reg : s.RegSize base (2*base) 3
  regCost : log 2 + s.K^(5*base) + s.K^(2*base) ≤ s.K^(10*base-3*base)
  actCost : s.K^(2*base) + (s.K^(base/2) + s.K^(base/32)) ≤ s.K^(4*base)
  size : 192/(3*base) ≤ log s.K
  stable : P*S^p*(P*S^p)*(2*s.K^(-(3*base)/3)) ≤ θ/4
  degree : p+p ≤ a.q
  width : responseWidth p d ≤ a.d
  high : 2*t ≤ a.e
  cap : responseCap p a.q (s.M*B) (s.M*P) ≤ a.P
  slope : responseSlope p S ≤ a.S
  project : padFactor a.q * (P+B*P) ≤ a.P

namespace WeakPlan
variable {s : Stage} {a : Allowance} {p : ℕ} {d e z P S B t R θ δ : ℝ}
  (q : WeakPlan s a p d e z P S B t R θ δ)
  {X U H Z : Type} [Fintype X] [Fintype U] [Fintype H] [Fintype Z]
  {μ : Law X} {u : X → U → ℝ} {h : X → H → ℝ} {A F : Coeff p U H Z}

include q

lemma hW : 1 ≤ P*S^p := one_le_mul_of_one_le_of_one_le q.hP (one_le_pow₀ q.hS)

lemma hWR : P*S^p ≤ R :=
  (le_mul_of_one_le_right (zero_le_one.trans q.hW) q.hW).trans q.raw

lemma dimU : d^p ≤ s.K^s.D :=
  (le_mul_of_one_le_right (zero_le_one.trans (one_le_pow₀ q.hd)) q.he).trans q.dimH

lemma dimH' : e ≤ s.K^s.D :=
  (le_mul_of_one_le_left (zero_le_one.trans q.he) (one_le_pow₀ q.hd)).trans q.dimH

lemma dimZ' : z ≤ s.K^s.D :=
  (le_mul_of_one_le_left (zero_le_one.trans q.hz) (one_le_pow₀ q.hd)).trans q.dimZ

lemma hwidth : 2 ≤ a.d := by
  have := q.hd
  refine le_trans ?_ q.width
  unfold responseWidth
  linarith only [show 0 ≤ (p:ℝ)*(2*d) by positivity]

lemma hslope : 2 ≤ a.S := by
  have h := mul_le_mul_of_nonneg_left q.hS (zero_le_two.trans (slotFactor_ge p))
  apply le_trans _ q.slope
  unfold responseSlope
  linarith only [h,slotFactor_ge p]

lemma gauges (hd : (Fintype.card U:ℝ) ≤ d) (he : (Fintype.card H:ℝ) ≤ e)
    (hz : (Fintype.card Z:ℝ) ≤ z)
    (hf : Op F (P*S^p)) (ha : Op (canonical A) (P*S^p)) :
    ∃ N Q : Gauge (Word U p), N.cost R (s.K^(10*gaugeRate s.α)) ∧
      Q.cost R (s.K^(10*gaugeRate s.α)) ∧ TestsPencil N F B s.M ∧
      TestsSlots Q A P S s.M := by
  have hu := (word_card_le q.hd hd (le_rfl : p ≤ p)).trans q.dimU
  obtain ⟨N,hn,hn'⟩ := pencil_gauge s.cover s.hk s.hd q.pair.hR s.ha0 s.ha q.cover hu
    (he.trans q.dimH') (hz.trans q.dimZ') (hf.mono q.hWR) q.hB
  have h1 (i : ℕ) (hi : i ≤ p) :
      (Fintype.card (Word U i):ℝ)*Fintype.card H ≤ s.K^s.D :=
    (mul_le_mul (word_card_le q.hd hd hi) he (by positivity)
      (zero_le_one.trans (one_le_pow₀ q.hd))).trans q.dimH
  have h2 (i : ℕ) (hi : i ≤ p) :
      (Fintype.card (Word U i):ℝ)*Fintype.card Z ≤ s.K^s.D :=
    (mul_le_mul (word_card_le q.hd hd hi) hz (by positivity)
      (zero_le_one.trans (one_le_pow₀ q.hd))).trans q.dimZ
  obtain ⟨Q,hq,hq'⟩ := slot_gauge s.cover s.hk s.hd q.pair.hR s.ha0 s.ha q.cover hu
    h1 h2 q.hp q.hP q.hS (ha.mono q.hWR)
  have hm := le_mul_of_one_le_left (exp_pos (s.K^s.a)).le
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := p))
  exact ⟨N,Q,(hn.mono le_rfl hm).cost q.list,hq.cost q.list,hn',hq'⟩

end WeakPlan
end LogRank.ScaleModel
