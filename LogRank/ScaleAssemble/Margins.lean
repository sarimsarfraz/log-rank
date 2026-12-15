module
public import LogRank.ScaleAssemble.Condition
public import LogRank.ScaleJoin.Main

/-! Numerical hypotheses used in the single invocation of the product transfer. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleAssemble
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleTransfer ScaleTransfer.Coord ScaleSlice ScaleCuts ScaleWeight ScaleProduct
open ScaleAlgebra (push push_apply push_mul_apply push_gram)

variable {X V U I J H : Type} [Fintype X] [Fintype V] [Fintype U] [Fintype I] [Fintype J]
  [Fintype H] {W : J → Type} [∀ j, Fintype (W j)]
  {S : I → Type} [∀ i, Fintype (S i)]
  {μ ν : Law X} {u : X → U → ℝ} {v : X → V → ℝ} {w : X → ∀ j, W j → ℝ}
  {s : X → H → ℝ} {A : Matrix ((∀ j, W j) × H) (V × U) ℝ}
  {N : Gauge U} {M : Gauge H}
  {K a b c B D P R Q T κ τ ξ ε : ℝ} {L : ℕ}

variable {p q C α : ℝ} {Lr Lp Lt : ℕ}

variable {M : Gauge (∀ i, S i)} {A : Matrix ((∀ j, W j) × (∀ i, S i)) (V × U) ℝ}
  {F : J → Matrix ((∀ j, W j) × (∀ i, S i)) (V × U) ℝ} {G : J → Gauge U}
  {t : X → ∀ i, S i → ℝ} {y : U → ℝ} {d : ℝ}

structure Margins (K D R p q ξ τ α c C B d κ Q : ℝ) (Lr Lp Lt : ℕ) : Prop where
  budget : ScaleWeight.Budget K (gaugeRate α) base B D Q (K^α) Lr
  op : R ≤ Q
  tau : 0 < τ
  tau_le : τ ≤ 1
  xi : 0 < ξ
  xi_le : ξ ≤ 1
  prec : 0 < d
  small : 0 < κ
  small_le : κ ≤ 1
  one_cut : R + (R/κ)^4 ≤ κ*Q
  all_cuts : R + q*(R/κ)^4 ≤ Q
  begin_error : q*(2*κ) ≤ τ/4
  end_error : q*(19*κ) ≤ d
  product_size : (2+D+q)^Lp ≤ log K
  transfer_size : (2+D+p+q+1/base+1/(ξ/1000)+log (2*Q/(τ/2)))^Lt ≤ log K
  gauge : log (q+1) + K^(10*gaugeRate α) ≤ K^(c*base)
  condition : Q * (exp (-(K^(base/3))) + q * exp (-(K^(base/2)))) ≤ τ/4
  compose : K^(base/3) + (K^(base/3)+4) + K^(base/8) ≤ K^(base/2)
  accuracy : 6*d ≤ τ/2 * ((τ/2)/Q)^(ξ/1000) *
    exp (-C*(D+1)*(1+1/(ξ/1000))/base)

lemma Margins.transfer_step
    (h : Margins K D R (Fintype.card I) (Fintype.card J) ξ τ α c C B d κ Q Lr Lp Lt)
    (g : ScaleJoin.Joined c C Lt) (hv : (Fintype.card V:ℝ) ≤ K^D)
    (hu : (Fintype.card U:ℝ) ≤ K^D)
    (hi : (Fintype.card ((∀ j, W j) × (∀ i, S i)):ℝ) ≤ K^D)
    (hA : Op A Q) (hN : N.cost Q (K^(c*base))) (hM : M.cost R (K^(10*gaugeRate α)))
    (hs : ∀ x, 0 < μ x → vnorm (v x) ≤ 1 ∧ N.adm (u x) ∧
      (∀ j, vnorm (w x j) ≤ 1) ∧ (∀ i, vnorm (t x i) ≤ 1) ∧ M.adm (product (t x)) ∧
      τ/2 ≤ |rawPair A v u w (low t) x|) :
    ∃ y, N.adm y ∧ exp (-(K^(base/3))) < μ.prob (fun x => Detected A M (v x) y d) := by
  have hg : K^(10*gaugeRate α) ≤ K^(c*base) := le_trans
    (le_add_of_nonneg_left (log_nonneg (by simp : (1:ℝ) ≤ Fintype.card J+1))) h.gauge
  obtain ⟨y,hy,he⟩ := g (e := base) (τ := τ/2) (ξ := ξ/1000)
    h.budget.room.two h.budget.one h.budget.size
    (by norm_num [base]) (by norm_num [base])
    (by linarith [h.xi]) (by linarith [h.xi_le]) (by linarith [h.tau])
    (by linarith [h.tau_le]) h.transfer_size hv hu hi μ A N M v u w t hA.bound hN
    (raise_cost hM h.op hg) hs
  refine ⟨y,hy,he.trans_le (μ.prob_mono fun x hx => ?_)⟩
  obtain ⟨f,r,hf,hr,hm,ht⟩ := hx
  exact ⟨f,r,⟨hf,hr,hm⟩,h.accuracy.trans_lt ht⟩

end LogRank.ScaleAssemble
