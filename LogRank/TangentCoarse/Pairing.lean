module
public import LogRank.TangentCoarse.Costs
public import LogRank.TangentOptimize.Linear

/-!
# Pairing a fixed tangent with the normalized bin and terminal seed
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open TangentOptimize
variable {t : Tools} {p : Plan t} {m d : ℕ} {a K σ ε : ℝ}
  {X U V P Y : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype P] [Fintype Y]
  {μ ν η : Law X} {v : Signal η V} {f : Signal η P} {W : Matrix (X × V) X ℝ}

abbrev response (η : Law X) (z : X → V × Y → ℝ) (W : Matrix (X × V) X ℝ)
    (g : X → Y → ℝ) := TangentOptimize.pair η z (action W g)

lemma response_sub (η : Law X) (z : X → V × U → ℝ) (W : Matrix (X × V) X ℝ)
    (u : X → U → ℝ) (D : Matrix U Y ℝ) (y : X → Y → ℝ) :
    response η z W u - response η (liftField Dᵀ z) W y =
    response η z W (u - fun x => D *ᵥ y x) := by
  rw [response,response,response,action_sub,pair_sub,action_linear,pair_move]
  rfl

lemma response_seed (η : Law X) (W : Matrix (X × V) X ℝ) (u : X → V → ℝ) :
    response η (seed X V) W u =
      (η.E fun x => ∑ i, action W u x (i,i)) / √(Fintype.card V:ℝ) := by
  simp only [response,TangentOptimize.pair,seed,dotProduct,Fintype.sum_prod_type,
    ite_mul,zero_mul,Finset.sum_ite_eq,mem_univ,ite_true,← Finset.mul_sum,
    Law.E_mul_left,div_eq_mul_inv,mul_comm]

lemma response_scale (η : Law X) (z : X → V × Y → ℝ) (W : Matrix (X × V) X ℝ)
    (y : X → Y → ℝ) (c : ℝ) : response η (c • z) W y = c * response η z W y := by
  simp only [response,TangentOptimize.pair,Pi.smul_apply,smul_dotProduct,smul_eq_mul,Law.E_mul_left]

namespace Plan

abbrev Applies (p : Plan t) (v : Signal η V) (f : Signal η P)
    (W : Matrix (X × V) X ℝ) (m : ℕ) (ε : ℝ) :=
  Estimates v f W p.K (5*p.D) rate p.b m p.T ε t.C t.L

lemma mismatch_pos (q : p.Costs) : 0 < p.mismatch :=
  add_pos_of_pos_of_nonneg q.terminal.slack.lpos (by positivity)

lemma Costs.mismatch_le (q : p.Costs) : p.mismatch ≤ 1 := by
  have hm := le_mul_of_one_le_left (mismatch_pos q).le p.g_one
  linarith only [hm,p.β_pos,q.mismatch]

lemma Costs.pull (q : p.Costs) (hm : p.m₀ ≤ m) (hm' : (m:ℝ) ≤ p.cap)
    {u : X → U → ℝ} {D : Matrix U Y ℝ} {y : X → Y → ℝ} {z : X → V × U → ℝ}
    (he : Bdd η (u - fun x => D *ᵥ y x) (tiny p.K p.σ^18))
    (hz : Bdd η z p.top) (hW : p.Applies v f W m ε) :
    response η z W u - response η (liftField Dᵀ z) W y ≤ p.charge := by
  rw [response_sub]
  have hi := p.m1.trans (Nat.cast_le.mpr hm)
  have hx := rms_le (pow_nonneg q.terminal.slack.lpos.le _) he
  have hr : 0 ≤ TangentQuantum.raw p.b m := by unfold TangentQuantum.raw; positivity
  have hb := (hW.bound _).trans (mul_le_mul_of_nonneg_left hx hr)
  exact (le_abs_self _).trans
    ((pair_bound (rms_le (zero_le_one.trans p.top_one) hz) hb).trans (q.raw _ hi hm'))

lemma Costs.first (q : p.Costs) {u : X → U → ℝ} {A : Matrix V U ℝ}
    (hv : 0 < Fintype.card V) (hd : (Fintype.card V:ℝ) ≤ p.K^p.D)
    (he : Bdd η (v.v - fun x => A *ᵥ u x) p.mismatch)
    (hn : Named η f.v (v.v - fun x => A *ᵥ u x) p.b)
    (hW : p.Applies v f W m ε) (hε : ε ≤ p.β) :
    0.05 ≤ response η (liftField Aᵀ (seed X V)) W u := by
  have hs : 0.06 ≤ response η (seed X V) W v.v := by rw [response_seed]; exact hW.self
  have hb : Bdd η (seed X V) 1 := fun x _ => (seed_norm X V hv x).le
  have hd' := hd.trans (rpow_le_rpow_of_exponent_le p.k1 (by linarith only [p.hd] :
    p.D ≤ 5*p.D))
  have hr := (hW.relative _ hd' (he.mono q.mismatch_le) hn).trans
    (add_le_add (mul_le_mul_of_nonneg_left (rms_le (mismatch_pos q).le he)
      (zero_le_one.trans p.g_one)) hε)
  have hh := (le_abs_self _).trans (pair_bound (rms_le zero_le_one hb) hr)
  rw [one_mul,← response,← response_sub] at hh
  exact le_trans (by norm_num : (0.05:ℝ) ≤ 0.06-0.01)
    (sub_le_iff_le_add.mpr (by linarith only [hs,hh.trans q.mismatch]))

lemma Costs.overhead (q : p.Costs) {A : ℝ} (hm : p.m₀ ≤ m) (hm' : (m:ℝ) ≤ p.cap)
    (hA : 0 ≤ A) (hA' : A ≤ (p.J:ℝ)*(m:ℝ)^(0.005:ℝ)) (hε : ε ≤ p.β) :
    loss p.penalty₀ p.R A p.top p.β p.b m p.G₀ ε p.β ≤ p.charge := by
  refine le_trans ?_ (q.transport m A (by exact_mod_cast hm) hm' hA hA')
  unfold Plan.overhead TangentOptimize.loss
  have hr : 0 ≤ TangentQuantum.raw p.b m := by unfold TangentQuantum.raw; positivity
  gcongr

end Plan
end LogRank.TangentCoarse

