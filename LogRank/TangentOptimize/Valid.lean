module
public import LogRank.TangentOptimize.Identity
public import LogRank.TangentOptimize.Certified
public import LogRank.TangentOptimize.JacBound

/-! Exact transport of a test through one stationary optimization step. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


namespace Point.Good
variable {K D H R A β : ℝ} {g : Point X Y Z V}
  {u : X → Y → ℝ} {y : X → Z → ℝ} (p : g.Good μ u y K D H R A β)
include p


lemma dim5 {c : ℝ} (hc : c ≤ K^(4*D)) : c ≤ K^(5*D) :=
  hc.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [p.base])
    (by linarith only [p.dim]))

lemma transfer {ν : Law X} {v : Signal ν U} {s : Signal ν S}
    {W : Matrix (X × U) X ℝ} {e b m T ε C H' ζ : ℝ} {L : ℕ} {z : X → U × Z → ℝ}
    (hν : ν.AC μ) (hU : (Fintype.card U : ℝ) ≤ K^(5*D))
    (hb : 1 ≤ b) (hε : 0 ≤ ε) (hζ : 0 ≤ ζ) (hB : 1 ≤ H')
    (t : Estimates v s W K (5*D) e b m T ε C L)
    (hnf : Named ν s.v (normalized H g.x) b) (hnh : Named ν s.v g.h b)
    (hz : Bdd ν z H') (hr : Almost ν (move (g.aux H) z) T ζ) :
    |pair ν z (action W y) - pair ν (move (g.old H) z) (action W u)| ≤
      loss H R A H' β b m (growth C (5*D) e) ε ζ := by
  have hH := zero_lt_one.trans_le p.oneH
  have hR := p.low
  have hV := p.dim5 p.dimV
  have hY : (Fintype.card Y : ℝ) ≤ K^(5*D) :=
    p.dimY.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [p.base])
      (by linarith only [p.dim]))
  have hUV : (Fintype.card (U × V) : ℝ) ≤ K^(2*(5*D)) := by
    rw [Fintype.card_prod,Nat.cast_mul,two_mul,Real.rpow_add (by linarith only [p.base] : 0 < K)]
    exact mul_le_mul hU hV (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hU)
  have hf : Bdd ν g.x H := fun x hx => p.normX _ (hν _ hx)
  have hh : Bdd ν g.h 1 := fun x hx => p.normH _ (hν _ hx)
  have haux : rms ν (move (g.aux H) z) ≤ H^2*H' :=
    rms_le (by positivity) (move_bdd (fun x _ => solve_op g.T (g.J x) p.oneH) hz)
  have hold : rms ν (move (g.old H) z) ≤ H^2*H' :=
    rms_le (by positivity) (move_bdd (fun x _ => old_op g.T (g.J x) p.oneH) hz)
  have hm := copies_nonneg hb (raw_nn t)
  have he : 0 ≤ TangentQuantum.error C (5*D) e b m ε := by unfold TangentQuantum.error growth; positivity
  have hj := weak_jac t g.F hV hY hUV p.normQ hH hf hnf hh hnh hζ hr haux he
  have hp := pair_bound hold (product_bound t p.normQ g.F hH hf hnf)
  have hβ := p.precision
  have hrem : rms ν (g.remainder H) ≤ 2*R^3*β :=
    rms_le (by positivity) (fun x hx => p.error _ (hν _ hx))
  have hx := pair_bound haux ((t.bound _).trans (mul_le_mul_of_nonneg_left hrem (raw_nn t)))
  have hc := pair_bound haux (action_constant W t.constant p.normC)
  have hd := pair_bound (rms_le (by positivity) hz) (action_constant W t.constant p.normD)
  exact (loss_identity p.oneH (p.identity hν W t.support z) hj hp hx hc hd).trans
    (loss_bound p.oneH p.low p.hH p.oneA p.hA hB hm hβ.le hε hζ)

lemma valid : (g.output H).Valid μ u y K D H R A β := by
  refine ⟨p.dimV,normalize_bdd (zero_lt_one.trans_le p.oneH) p.normX,p.normH,
    fun x _ => solve_op g.T (g.J x) p.oneH,fun x _ => old_op g.T (g.J x) p.oneH,?_,?_,?_⟩
  · intro U _ ν z M
    exact p.cert_aux
  · intro U _ ν z M
    exact p.cert_old
  · intro U P _ _ ν v w W e b m T ε C H' ζ L z
    exact p.transfer

end Point.Good

end LogRank.TangentOptimize
