module
public import LogRank.TangentCoarse.Plan

/-!
# Charging one application of the small-factor inverse theorem
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open TangentOptimize TangentArity
variable {t : Tools} {p : Plan t} {m i : ℕ} {a : ℝ}
  {X U V : Type} [Fintype X] [Fintype U] [Fintype V]
  {μ ν : Law X} {v : Signal ν V}

lemma scalar_weaken {u : X → U → ℝ} {K a b : ℝ}
    (h : Scalar μ K a u) (hk : 1 ≤ K) (hle : b ≤ a) : Scalar μ K b u := by
  intro A hA t ht
  refine (h A hA t ht).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num))
  exact mul_le_mul_of_nonneg_right (neg_le_neg (rpow_le_rpow_of_exponent_le hk hle))
    (sq_nonneg _)

def LowGap (v : Signal ν V) (m : ℕ) : Prop :=
  v.H - (v.copies (copiesAt m)).H/copiesAt m ≤ 1.30*log (copiesAt m:ℝ)

namespace Plan
variable {u : X → U → ℝ} {h : History X U p.J}

abbrev Account (p : Plan t) (m : ℕ) (μ : Law X) (u : X → U → ℝ)
    (h : History X U p.J) (i : ℕ) : Prop :=
  h.Valid μ u (p.price m) (p.width m (Fintype.card U))
    (p.companion m (Fintype.card U)) p.cap (tiny p.K p.σ) i

lemma Loop.price_tiny (q : p.Loop m) (j : Index p.J) :
    tiny p.K p.σ ≤ (p.price m j)⁻¹ := by
  have hp := zero_lt_one.trans_le (p.price_ge q.degree j)
  rw [← one_div,le_div_iff₀ hp,mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ q.slack.lpos.le) q.cost
  have hi : p.cap^2 ≤ (p.rounds:ℝ) := by
    rw [rounds,Nat.cast_add,Nat.cast_one]
    exact (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)
  linarith only [(q.price_le j).trans (le_self_pow₀ p.cap_one (by decide : 2 ≠ 0)),hi,hp]

lemma Loop.inverse_cost (q : p.Loop m) {j : Index p.J} :
    3*(p.price m j)⁻¹ ≤ 1/(copiesAt m:ℝ)^(j.val.val^t.A) := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast q.degree
  have hn : 0 < (copiesAt m:ℝ) := (rpow_pos_of_pos hm _).trans_le (Nat.le_ceil _)
  rw [← div_eq_mul_inv,div_le_div_iff₀ (zero_lt_one.trans_le (p.price_ge q.degree j))
    (by positivity),one_mul]
  exact q.ticket j

lemma Loop.dimensions (q : p.Loop m) (hd : Fintype.card V ≤ Fintype.card U)
    (j : Index p.J) :
    (Fintype.card V:ℝ)^(1/(j.val.val:ℝ))*(copiesAt m:ℝ)^(j.val.val^t.A) ≤
      p.width m (Fintype.card U) j := by
  exact mul_le_mul (rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hd) (by positivity))
    (by linarith only [q.ticket j,p.price_ge q.degree j]) (by positivity) (by positivity)

set_option maxHeartbeats 800000 in
/-- The output of the inverse theorem is charged on the new support.
Its marginal estimate is retained for every future nearly flat law. -/
theorem Loop.witness (q : p.Loop m) (ha : 0.09 ≤ a)
    (hv : Ready v p.K p.D p.σ a (p.Q m)) (hg : ¬LowGap v m)
    {D : Matrix V U ℝ} {w : ℝ}
    (hd : Fintype.card V ≤ Fintype.card U) (hD : Op D 1) (hw : 1/2 ≤ w)
    (he : Bdd ν (v.v - fun x => w⁻¹ • (D *ᵥ (u - h.total) x)) (tiny p.K p.σ))
    (hh : p.Account m ν u h i) :
    ∃ (ρ : Law X) (h' : History X U p.J),
      Shift ν ρ (p.K^(3*rate)) ∧ p.Account m ρ u h' (i+1) := by
  have hk := q.slack
  have hV : 0 < (Fintype.card V:ℝ) := (rpow_pos_of_pos p.k0 _).trans_le hv.lower
  have hp : ∀ j : ℕ, 1 ≤ j → j ≤ 2*⌈(copiesAt m:ℝ)^((2+p.D/rate)^t.B)⌉₊ →
      Scalar ν p.K rate (v.copies j).v := by
    intro j hj hj'
    exact scalar_weaken (hv.powers _ hj hj') p.k1
      (by unfold rate; linarith only [hk.le,ha])
  obtain ⟨ρ,hρ,j,hj,hj',L,R,hL,hR,F,hF,hL',hR',hmarg,f,g,hf,hg',hpair⟩ :=
    t.inverse v p.hk p.d1 (by norm_num [rate]) (by norm_num [rate]) q.lower q.upper
      ((rpow_le_rpow_of_exponent_le p.k1 (by norm_num [rate] : rate/2000 ≤ rate)).trans
        hv.lower) hv.dim hv.iso hp (lt_of_not_ge hg)
  let l : Index p.J := ⟨⟨j,Nat.lt_succ_of_le (p.jle hj')⟩,hj⟩
  have hc := p.price_ge q.degree l
  have hc₀ := zero_lt_one.trans_le hc
  have hρ' : Shift ν ρ (p.K^(3*rate)) := hρ
  have hext : ∀ τ, Flat τ u (tiny p.K p.σ) → External τ u (Dᵀ * F) (3*tiny p.K p.σ) :=
    fun _ hτ => external_map hk hD hF hd hV hτ hv.flat hmarg
  have hsmall := (hD.transpose.on_right (Op.of_small hF)).small
  have hs := q.dimensions hd l
  have hb := Piece.block_valid hsmall hf hg' (inv_nonneg.mpr hc₀.le) (inv_le_one_of_one_le₀ hc)
    (hL'.trans hs)
    (hR'.trans (mul_le_mul (Nat.cast_le.mpr hd) hs (by positivity) (Nat.cast_nonneg _))) hext
  refine ⟨ρ,_,hρ',(hh.shift hρ').extend hb hc₀ (q.price_le l) ?_⟩
  intro x hx
  refine History.block_energy hsmall (hf x hx) (hg' x hx) (inv_nonneg.mpr hc₀.le) ?_
  exact witness_pair hF (hf x hx) (hg' x hx) hw (inv_nonneg.mpr hc₀.le)
    ((he x (hρ'.support hx)).trans (q.price_tiny l))
    ((q.inverse_cost (j := l)).trans (hpair x hx))

end Plan
end LogRank.TangentCoarse

