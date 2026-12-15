module
public import LogRank.ScaleModel.ChannelCost

/-! The discrepancy witness would contradict uniform residual orthogonality. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate


open ScaleCuts Channel
namespace ReplaceData.Checks
variable {b : ReplaceData} {G R τ δ κ ε c : ℝ} (h : b.Checks G R τ δ κ ε)
  {I Z V X : Type} [Fintype I] [DecidableEq I] [Fintype Z] [Fintype V] [Fintype X]
  {μ ν : Law X} {T : I → Channel Z b.p}
  {u : X → ∀ i, (T i).Low → ℂ} {w : X → ∀ i, (T i).H → ℂ}
  {z : X → V → ℝ} {L : Matrix V (RealSpace (I → Z)) ℝ}

include h
lemma adjusted_bound (hI : Fintype.card I ≤ b.m)
    (hv : (Fintype.card V:ℝ) ≤ b.h) (hz : (Fintype.card Z:ℝ) ≤ b.z)
    (hf : ∀ i, b.Fits (T i)) (hl : Op L b.witnessCap)
    (hu : ∀ x, 0 < ν x → ∀ i, (T i).tested (b.s.M*b.P) b.S b.cap (u x i))
    (hw : ∀ i, CBdd ν (fun x => w x i) 1)
    (hs : ∀ i, Recenter ν b.s.K finalRate b.variance (fun x => encode (u x i)))
    (ht : ∀ i, Recenter ν b.s.K finalRate b.variance (scaled b.cap (values T u w i)))
    (ho : b.a.Orthogonal μ z c b.ω) (hn : Shift μ ν c) (hb : Bdd ν z 1) :
    |ν.E (fun x => z x ⬝ᵥ L *ᵥ encode (adjusted T ν u w x))| ≤ 2*δ := by
  have ht' (i : I) : CBdd ν (values T u w i) b.cap :=
    output_bdd (fun x hx => hu x hx i) (hw i)
  refine le_trans (remainder_pair_bound (y := kept T ν u w) h.plan h.hwidth h.hpad
    hI (h.two hI hv hz) (sq_nonneg _) (prod1 b) h.prod2 ht ht' hl
    (zero_lt_one.trans_le h.cap1) (h.tensorCost hI) ho hn hb h.G0 h.hω.le h.hκ.le ?_)
      (h.remainderCost hI)
  intro i
  have hp := (hl.comp
    (pin_op (fun j => (ht' j).mean) h.cap1 i).realMap).mono (h.pinCost hI)
  have he := Channel.one (hf i).side (h.fits_raw (hf i)) hp (fun x hx => hu x hx i)
    (hw i) (zero_lt_one.trans_le (h.hl.trans h.ht)) h.hκ.le h.groupRaw
    (h.pairError hv (hf i) (hs i)) (mul_nonneg (zero_le_one.trans b.s.hm)
      (zero_le_one.trans h.hP)) h.hS (zero_le_one.trans h.cap1) h.degree.ge ho hn hb h.G0
    h.groupCost (le_trans (by unfold responseWidth; gcongr; exact (hf i).low) h.low)
    (by linarith only [h.high]) h.groupAllowance h.slope
  simpa only [← mulVec_mulVec,realMap_apply,values,kept] using he

def oldLow (μ : Law X) (T : I → Channel Z b.p) (u : X → ∀ i, (T i).Low → ℂ) :=
  cmean μ (fun x => ScaleTransfer.product (u x))

def oldHigh (μ : Law X) (T : I → Channel Z b.p) (w : X → ∀ i, (T i).H → ℂ) :=
  fun i => cmean μ (fun x => w x i)

lemma shifted_bound (hI : Fintype.card I ≤ b.m)
    (hv : (Fintype.card V:ℝ) ≤ b.h) (hz : (Fintype.card Z:ℝ) ≤ b.z)
    (hf : ∀ i, b.Fits (T i)) (hl : Op L b.witnessCap)
    (hu : ∀ x, 0 < μ x → ∀ i, (T i).tested (b.s.M*b.P) b.S b.cap (u x i))
    (hw : ∀ i, CBdd μ (fun x => w x i) 1)
    (hs : ∀ i, Recenter ν b.s.K finalRate b.variance (fun x => encode (u x i)))
    (ht : ∀ i, Recenter ν b.s.K finalRate b.variance (scaled b.cap (values T u w i)))
    (ho : b.a.Orthogonal μ z (b.s.K^(base/32)) b.ω)
    (hn : Shift μ ν (b.s.K^(base/32))) (hb : Bdd μ z 1)
    (hu' : Stable μ b.s.K (fun x => ScaleTransfer.product (u x)))
    (hw' : ∀ i, Stable μ b.s.K (fun x => w x i)) :
    ν.E (fun x => z x ⬝ᵥ L *ᵥ encode
      (Channel.delta T (oldLow μ T u) (oldHigh μ T w) (u x) (w x))) ≤ 3*δ := by
  have hu'' := fun x hx => hu x (hn.support hx)
  have hw'' := fun i => (hw i).shift hn
  have hf' (i : I) : Op (T i).matrix b.raw := (h.fits_raw (hf i)).grouped
  have hv' := fun i => (hw' i ν hn.change).trans (finalNoise_mean b.s)
  have hc' := (hu' ν hn.change).trans (finalNoise_mean b.s)
  have he := (delta_pair hf' hu'' hw'' (fun i => (hs i).spread)
    (fun i => (hw i).mean) hv' hc' h.cap1 (finalNoise_pos _).le (hb.shift hn) hl).trans
      ((h.driftCost hI).trans h.omegaBound)
  have hh := h.adjusted_bound hI hv hz hf hl hu'' hw'' hs ht ho hn (hb.shift hn)
  unfold oldLow oldHigh
  linarith only [(abs_le.mp he).2,(abs_le.mp hh).2]

lemma no_witness (hI : Fintype.card I ≤ b.m)
    (hv : (Fintype.card V:ℝ) ≤ b.h) (hz : (Fintype.card Z:ℝ) ≤ b.z)
    (hf : ∀ i, b.Fits (T i)) (hl : Op L b.witnessCap)
    (hu : ∀ x, 0 < μ x → ∀ i, (T i).tested (b.s.M*b.P) b.S b.cap (u x i))
    (hw : ∀ i, CBdd μ (fun x => w x i) 1)
    (ho : b.a.Orthogonal μ z (b.s.K^(base/32)) b.ω) (hb : Bdd μ z 1)
    (hu' : Stable μ b.s.K (fun x => ScaleTransfer.product (u x)))
    (hw' : ∀ i, Stable μ b.s.K (fun x => w x i)) :
    μ.E (fun x => z x ⬝ᵥ L *ᵥ encode
      (Channel.delta T (oldLow μ T u) (oldHigh μ T w) (u x) (w x))) ≤ 100*δ := by
  let f := fun x => L *ᵥ encode (Channel.delta T (oldLow μ T u) (oldHigh μ T w) (u x) (w x))
  have hm : cnorm (oldLow μ T u) ≤ 1 :=
    CBdd.mean (f := fun x => ScaleTransfer.product (u x)) (fun x hx => cproduct_unit
      (fun i => (hu x hx i).unit))
  have hmax : Bdd μ f R := by
    intro x hx
    apply le_trans _ (h.deltaRaw hI)
    apply hl.eval
    rw [encode_norm]
    exact delta_norm (fun i => (h.fits_raw (hf i)).grouped)
      (fun i => (hu x hx i).unit) (fun i => hw i x hx) (fun i => (hw i).mean) hm
  by_contra! hlow
  obtain ⟨ρ,hρ,hkeep⟩ := Shift.of_gap μ (fun x => z x ⬝ᵥ f x) (t := 4*δ)
    h.hδ h.R0 (hlow.le.trans' (by linarith only [h.hδ])) (fun x hx =>
      (le_abs_self _).trans ((hb.dot hmax x hx).trans (by linarith only [h.hδ])))
  have hi : (2*Fintype.card I:ℝ) ≤ 10*(b.m+1:ℝ) := by
    linarith only [(Nat.cast_le.mpr hI : (Fintype.card I:ℝ) ≤ b.m),Nat.cast_nonneg (α := ℝ) b.m]
  obtain ⟨ν,hν,hs,ht⟩ := Channel.fresh h.fresh hi h.rate
    (fun i => h.width_pair (hf i)) (h.width_value hz)
    (fun x hx => hu x (hρ.support hx)) (fun i => (hw i).shift hρ) (zero_lt_one.trans_le h.cap1)
  have hlo : 4*δ ≤ ν.E (fun x => z x ⬝ᵥ f x) :=
    ν.le_E_of_forall_le (fun x hx => hkeep x (hν.support hx))
  have hhi := h.shifted_bound hI hv hz hf hl hu hw hs ht ho (hρ.step hν h.cost) hb hu' hw'
  exact (show 3*δ < 4*δ by linarith only [h.hδ]).not_ge (hlo.trans hhi)

end ReplaceData.Checks
end LogRank.ScaleModel
