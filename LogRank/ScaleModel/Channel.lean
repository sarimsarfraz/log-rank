module
public import LogRank.ScaleModel.Expansion
public import LogRank.ScaleModel.ReplaceSpec

/-! A single output channel and the estimate on its centered low factor. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate


open ScaleCuts
variable {Z X V : Type} [Fintype Z] [Fintype X] [Fintype V] {p : ℕ}
  {μ ν : Law X} {A B M P S c R δ ε t N e : ℝ} {a : Allowance} {z : X → V → ℝ}

/-- One position of a word. The high input H may be a dummy singleton, as may
the final low input J. -/
structure Channel (Z : Type) (p : ℕ) where
  U : Type
  H : Type
  J : Type
  fu : Fintype U
  fh : Fintype H
  fj : Fintype J
  coeff : Coeff p U (H × J) Z

attribute [instance] Channel.fu Channel.fh Channel.fj

namespace Channel
variable (T : Channel Z p)

abbrev Low := Word T.U p × T.J

def matrix := grouped (canonical T.coeff)

def output (u : T.Low → ℂ) (w : T.H → ℂ) := cslice T.matrix u *ᵥ w

def tested (P S B : ℝ) (u : T.Low → ℂ) : Prop := AcceptedGroup T.coeff P S B u

variable {T} {u : X → T.Low → ℂ} {w : X → T.H → ℂ}

lemma tested.bound {y : T.Low → ℂ} (h : T.tested P S B y) :
    COp (cslice T.matrix y) B := h.value

lemma tested.unit {y : T.Low → ℂ} (h : T.tested P S B y) : cnorm y ≤ 1 := by
  obtain ⟨v,g,⟨d,f,hd,rfl⟩,hg,rfl⟩ := h.decomp
  rw [cnorm_pair,cnorm_real_smul,abs_of_nonneg (pow_nonneg hd.nn _)]
  apply (mul_le_of_le_one_right (mul_nonneg (pow_nonneg hd.nn _) (cnorm_nn _)) hg).trans
  exact (mul_le_of_le_one_right (pow_nonneg hd.nn _) (cword_unit hd.unit)).trans
    (pow_le_one₀ hd.nn hd.le_one)

lemma tested.output_unit {y : T.Low → ℂ} {v : T.H → ℂ} (h : T.tested P S B y)
    (hv : cnorm v ≤ 1) : cnorm (T.output y v) ≤ B := by
  simpa only [output,mul_one] using h.bound.eval hv

lemma output_bdd (hu : ∀ x, 0 < μ x → T.tested P S B (u x)) (hw : CBdd μ w 1) :
    CBdd μ (fun x => T.output (u x) (w x)) B :=
  fun x hx => (hu x hx).output_unit (hw x hx)

lemma output_mean (hu : ∀ x, 0 < μ x → T.tested P S B (u x))
    (hB : 0 ≤ B) {v : T.H → ℂ} (hv : cnorm v ≤ 1) :
    cnorm (T.output (cmean μ u) v) ≤ B := by
  simpa only [output,mul_one] using
    (cslice_mean_op hB (fun x hx => (hu x hx).bound)).eval hv

lemma one (hlast : LastSize T.H T.J t e)
    (ha : Op (canonical T.coeff) (P*S^p))
    {L : Matrix V (RealSpace Z) ℝ} (hl : Op L M)
    (hu : ∀ x, 0 < ν x → T.tested P S B (u x)) (hw : CBdd ν w 1)
    (ht : 0 < t) (hd : 0 ≤ δ) (hr : M*((P*S^p)*4) ≤ R)
    (hp : PairError ν (fun x => encode (u x)) (RealSpace T.H) V t R δ)
    (hP : 0 ≤ P) (hS : 1 ≤ S) (hB : 0 ≤ B) (hq : p+p ≤ a.q)
    (ho : a.Orthogonal μ z c ε) (hn : Shift μ ν c) (hz : Bdd ν z 1) (hN : 0 < N)
    (hM : M*(B+B) ≤ N) (hU : responseWidth p (Fintype.card T.U) ≤ a.d)
    (he : 2*e ≤ a.e) (hcap : groupCap p a.q M P ≤ N*a.P)
    (hsl : responseSlope p S ≤ a.S) :
    |ν.E (fun x => z x ⬝ᵥ L *ᵥ encode (T.output (u x) (w x) -
      T.output (cmean ν u) (w x)))| ≤ N*ε+δ := by
  obtain ⟨f,hf,hb,hh⟩ := one_group hlast ha hl hw ht hd hr hp hu hP hS hB hq
  have hs : 0 ≤ responseSlope p S := by
    have := zero_le_one.trans hS
    unfold responseSlope slotFactor
    positivity
  have ht := ho.approx hn hz hf hb hh hN hM hU he hcap hs hsl
  simpa only [response,output,matrix,cslice_sub,sub_mulVec] using ht

end Channel

end LogRank.ScaleModel
