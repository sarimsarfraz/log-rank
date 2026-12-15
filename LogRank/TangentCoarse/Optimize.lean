module
public import LogRank.TangentCoarse.Residual

/-!
# Selecting a smaller target and its test transport
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open TangentOptimize
variable {t : Tools} {p : Plan t} {m i : ℕ} {a : ℝ}
  {X U V : Type} [Fintype X] [Fintype U] [Fintype V]
  {μ ν ρ : Law X} {u : Signal μ U}
namespace Plan

structure Level (p : Plan t) (m : ℕ) : Prop where
  loop : p.Loop m
  precision : p.β ≤ 1/100
  opt : optSize p.K p.D p.J p.cap p.s p.β p.σ ^ t.N ≤ log p.K
  coeff : ∀ j, p.coeff m j ≤ p.cap
  marginal : ∀ j, 3*tiny p.K p.σ*p.price m j^12 ≤ p.marg
  room : ∀ j, p.price m j ^ 3 ≤ p.K^(0.0005:ℝ)

def Next (p : Plan t) (a : ℝ) (m : ℕ) (u : Signal μ U) : Prop :=
  ∃ (ν : Law X) (j : Index p.J) (Y : Type) (_ : Fintype Y)
      (y : X → Y → ℝ) (r : Route X U Y),
    Shift μ ν (p.K^(a-2*p.σ)) ∧ Target ν y p.K p.D p.δ (a-12*p.σ) ∧
    (Fintype.card Y:ℝ) ≤ p.markDim m (Fintype.card U) j ∧
    r.Valid ν u.v y p.K p.D p.penalty₀ p.R ((p.J:ℝ)*p.coeff m j) p.β

lemma inv_index {J : ℕ} (j : Index J) : 1/(j.val.val:ℝ) ≤ 1/2 :=
  one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast j.property)

lemma Level.space (q : p.Level m) {d c : ℝ} (hd : 0 ≤ d)
    (hle : d ≤ p.K^c) (j : Index p.J) :
    p.markDim m d j ≤ p.K^(c*(1/(j.val.val:ℝ))+0.0005) := by
  rw [markDim,width,rpow_add p.k0,rpow_mul p.k0.le]
  have hn : 0 ≤ 1/(j.val.val:ℝ) := by positivity
  have hr := rpow_le_rpow hd hle hn
  rw [show p.price m j ^ 2 * (d ^ (1 / (j.val.val:ℝ)) * p.price m j) =
    d ^ (1 / (j.val.val:ℝ)) * p.price m j^3 by ring]
  exact mul_le_mul hr (q.room j) (pow_nonneg (zero_le_one.trans (p.price_ge q.loop.degree j)) _)
    (rpow_nonneg (rpow_nonneg p.k0.le _) _)

lemma Level.fits (q : p.Level m) (hu : Input u p.K p.D p.σ a)
    (j : Index p.J) : p.markDim m (Fintype.card U) j ≤ p.K^p.D := by
  refine (q.space (Nat.cast_nonneg _) hu.dim j).trans ?_
  exact rpow_le_rpow_of_exponent_le p.k1 (by
    linarith only [p.hd,mul_le_mul_of_nonneg_left (inv_index j) p.d0.le])

lemma Level.width (q : p.Level m)
    {h : History X U p.J} (hv : p.Account m ν u.v h i) (j : Index p.J) :
    (Fintype.card (h.p j).L:ℝ) ≤ p.markDim m (Fintype.card U) j := by
  have hp := zero_lt_one.trans_le (p.price_ge q.loop.degree j)
  exact (hv.groups j).dimL.trans (mul_le_mul_of_nonneg_right (hv.charged hp)
    (mul_nonneg (by positivity) hp.le))

lemma Level.companion (q : p.Level m) (hu : Input u p.K p.D p.σ a)
    {h : History X U p.J} (hv : p.Account m ν u.v h i) (j : Index p.J) :
    (Fintype.card (h.p j).R:ℝ) ≤ p.K^(3*p.D) := by
  have hp := zero_lt_one.trans_le (p.price_ge q.loop.degree j)
  have hw : 0 ≤ p.width m (Fintype.card U) j := mul_nonneg (by positivity) hp.le
  calc
    _ ≤ h.k j * p.companion m (Fintype.card U) j := (hv.groups j).dimR
    _ = (Fintype.card U:ℝ) * (h.k j*p.width m (Fintype.card U) j) := mul_left_comm _ _ _
    _ ≤ p.K^p.D * p.K^p.D := mul_le_mul hu.dim
      ((mul_le_mul_of_nonneg_right (hv.charged hp) hw).trans (q.fits hu j))
      (mul_nonneg (hv.groups j).nn hw) (rpow_nonneg p.k0.le _)
    _ ≤ _ := by
      rw [← rpow_add p.k0]
      exact rpow_le_rpow_of_exponent_le p.k1 (by linarith only [p.hd])

lemma Level.future (q : p.Level m) (hν : Shift μ ν (p.K^(a-2*p.σ)/2))
    (hρ : Change ν ρ (p.K^(a-12*p.σ+2*p.σ))) : Shift μ ρ (p.K^(a-2*p.σ)) := by
  refine hν.step hρ ?_
  have hh := q.loop.slack.pay (a := a-12*p.σ+2*p.σ) (c := a-2*p.σ)
    (by linarith only [q.loop.slack.lle] : 2*tiny p.K p.σ ≤ 1)
    (by linarith only [p.hσ])
  linarith only [hh]

set_option maxHeartbeats 700000 in
theorem Level.smaller (q : p.Level m) (hu : Input u p.K p.D p.σ a)
    (ha : 0.09 ≤ a) (ha' : a ≤ 0.20) (h : p.Fitted a m u) : p.Next a m u := by
  obtain ⟨ν,b,i,hν,hb,ht⟩ := h
  have hs := q.loop.slack.le
  have hs' := p.hσ
  have hm := q.loop.degree
  have hp (j : Index p.J) := zero_lt_one.trans_le (p.price_ge hm j)
  have hd : p.K^p.D ≤ p.K^(3*p.D) :=
    rpow_le_rpow_of_exponent_le p.k1 (by linarith only [p.hd])
  have hdim (j : Index p.J) := (q.width hb j).trans ((q.fits hu j).trans hd)
  have hunit : ∀ x, 0 < ν x → vnorm (u.v x) = 1 := by
    intro x hx
    simp only [vnorm,u.unit x (hν.support hx),sqrt_one]
  have he (ρ : Law X) (hρ : Change ν ρ (p.K^(a-12*p.σ+2*p.σ))) (j : Index p.J) :
      External ρ u.v (b.maps (p.price m) j) p.marg := by
    refine hb.external (hp j) q.loop.slack.lpos.le ?_ (q.marginal j)
    exact (hu.future q.loop.slack ha ha' (q.future hν hρ)).mono
      (pow_le_of_le_one q.loop.slack.lpos.le q.loop.slack.lone (by decide))
  obtain ⟨ρ,j,y,r,hρ,hy,hc,hl,hv,hr⟩ :=
    t.optimize u.v (b.maps (p.price m)) (b.lefts (p.price m)) (b.rights (p.price m))
      (p.coeff m) (μ := ν) (α := a-12*p.σ) p.hk p.d1 p.arity p.cap_one p.score_pos
      p.score_size p.β_pos q.precision (by linarith) (by linarith) p.hσ (by linarith)
      q.opt (hu.dim.trans hd) ((signal_bdd u).shift hν) hdim (q.companion hu hb)
      (p.coeff_mono hm) (p.coeff_ge hm) q.coeff (fun j => hb.op (hp j))
      (fun j => hb.left (hp j)) (fun j => hb.right (hp j)) (hb.score hp hunit ht) he
  have hw := q.width hb j
  refine ⟨ρ,j,(b.p j).L,inferInstance,y,r,q.future hν hρ,
    ⟨hw.trans (q.fits hu j),hy,hc,hl,?_⟩,hw,hr⟩
  exact le_trans (by nlinarith only [p.hδ,p.hδ']) hv

end Plan
end LogRank.TangentCoarse

