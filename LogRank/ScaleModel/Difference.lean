module
public import LogRank.ScaleModel.ChannelGauge

/-! The residual pairing recurrence for all regular channel tests. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate


open ScaleCuts Channel
namespace ReplaceData.Checks
variable {b : ReplaceData} {G R τ δ κ ε : ℝ} (h : b.Checks G R τ δ κ ε)
  {X I Z V U : Type} [Fintype X] [Fintype I] [DecidableEq I]
  [Fintype Z] [Fintype V] [Fintype U]
  {T : I → Channel Z b.p} {μ : Law X}
  {z : X → V → ℝ} {L : Matrix (I → Z) (U × V) ℝ} {a : X → U → ℝ}
  {u : X → ∀ i, (T i).U → ℝ} {g : X → ∀ i, (T i).J → ℝ}
  {w : X → ∀ i, (T i).H → ℝ}

include h

lemma difference_bound
    (hI : Fintype.card I ≤ b.m) (hf : ∀ i, b.Fits (T i))
    (hd : (Fintype.card U:ℝ) ≤ b.s.K^b.s.D)
    (hv : (Fintype.card V:ℝ) ≤ b.h) (hz : (Fintype.card Z:ℝ) ≤ b.z)
    (hl : Op L (b.largeBase G ^ 2))
    (ha : Bdd μ a 1) (hb : Bdd μ z 1)
    (hu : ∀ x, 0 < μ x → ∀ i, vnorm (u x i) ≤ 1)
    (hg : ∀ x, 0 < μ x → ∀ i, vnorm (g x i) ≤ 1)
    (hw : ∀ x, 0 < μ x → ∀ i, vnorm (w x i) ≤ 1)
    (hc : ∀ x, 0 < μ x → ∀ i, Caps (T i).coeff (u x i) b.P b.S)
    (hq : ∀ x, 0 < μ x → ∀ i, Op (slice (T i).matrix
      (prodVec (power b.p (u x i)) (g x i))) b.B₁)
    (hi : ∀ x, 0 < μ x → Op (slice L (a x)) b.inputCap)
    (ho : b.a.Orthogonal μ z (b.s.K^(base/2)+b.s.K^(base/32)) b.ω)
    (hr : Regular μ b.s.K b.s.α z a w (fun x => actualSlots T (u x) (g x))) :
    |difference μ L z a T u g w| ≤ τ := by
  have hy := PowerLimit.self (h.twoG.trans h.GY)
  obtain ⟨N,hn,ht⟩ := h.inputGauge hI hd hv hz
    (hl.mono (h.Y_le_R (hy.pow 2) (by omega)))
  obtain ⟨Q,hq',ht'⟩ := h.highGauge hI hf hz
  have hj := flat_op (T := T) (fun i => (h.fits_raw (hf i)).grouped)
  have hcross := (hl.crossing hj).mono
    (h.Y_le_R ((h.rawY.pow _).mul (hy.pow 2)) (by omega))
  have hcard : (Fintype.card I:ℝ) ≤ b.Q :=
    Nat.cast_le.mpr (le_trans (by omega) (bigQ b))
  have hsize := h.cutSize (slotCount hI) hcard (by positivity) (by positivity)
  have hdim : (Fintype.card ((∀ i, (T i).H) × (∀ j, Slot T j)):ℝ) ≤ b.s.K^b.s.D := by
    rw [Fintype.card_prod,Fintype.card_congr (organize T),← Fintype.card_prod]
    exact h.width_channels hI hf
  by_contra! hbad
  rw [← flat_discrepancy] at hbad
  obtain ⟨ν,a',w',t',hν,ha',hg',hw',hs',hwin⟩ := extract_eq
    (W := fun i => (T i).H) (S := Slot T)
    b.s.extract hsize (h.width_le (h.width_h hv) (by omega)) hd hdim μ _ N _ z a w
    (fun x => actualSlots T (u x) (g x)) hcross hn hq'
    (fun x hx => ⟨hb x hx,ht.actual _ (ha x hx) (hi x hx),hw x hx,
      actualSlots_unit (hu x hx) (hg x hx),
      lowGauge_adm ht' (hu x hx) (hg x hx) (hc x hx) (hq x hx)⟩) hr hbad.le
  obtain ⟨s,hs,he⟩ := lowGauge_choose (T := T) (t := t') ht'
    (fun x hx => (hg' x hx).2.2)
  rw [flat_witness ν L z a' w' he] at hwin
  obtain ⟨M,hm,hm'⟩ := real_phase (ht.real ha').transpose.lift ν z
    (fun x => Channel.delta T (cmean ν (fun y => ScaleTransfer.product (s y)))
      (fun i => cmean ν (fun y => w' y i)) (s x) (w' x))
  unfold opC at hwin
  rw [hm'] at hwin
  have hno := h.no_witness hI hv hz hf hm hs (fun i x hx => (hg' x hx).1 i)
    (ho.shift hν le_rfl) (hb.shift hν) (bundle_stable hs' he) hw'
  exact (h.precision_le (slotCount hI) hcard).not_gt (hwin.trans_le hno)

#print axioms difference_bound
end ReplaceData.Checks
end LogRank.ScaleModel
