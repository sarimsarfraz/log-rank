module
public import LogRank.ScaleModel.ComplexMean

/-! Packaging one application of the cut extraction theorem with explicit parameters. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate


open ScaleCuts

def precision (C D R ξ τ i j : ℝ) :=
  τ * (τ/R)^ξ * exp (-C*(D+i+j+1)/ξ)

structure CutBudget (K D R ξ τ i j : ℝ) (L : ℕ) : Prop where
  hk : 2 ≤ K
  hd : 1 ≤ D
  hr : 4 ≤ R
  hξ : 0 < ξ
  hξ' : ξ ≤ 1
  ht : 0 < τ
  ht' : τ ≤ 1
  large : (2+D+i+j+1/ξ+log (2*R/τ))^L ≤ log K

variable {X V U I J : Type} [Fintype X] [Fintype V] [Fintype U] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J] {W : J → Type} {S : I → Type}
  [∀ j, Fintype (W j)] [∀ i, Fintype (S i)] {α C K D R ξ τ : ℝ} {L : ℕ}

lemma extract_eq (he : Extract α C L)
    (hb : CutBudget K D R ξ τ (Fintype.card I) (Fintype.card J) L)
    (hV : (Fintype.card V:ℝ) ≤ K^D) (hU : (Fintype.card U:ℝ) ≤ K^D)
    (hW : (Fintype.card ((∀ j, W j) × (∀ i, S i)):ℝ) ≤ K^D)
    (μ : Law X) (A : Matrix ((∀ j, W j) × (∀ i, S i)) (V × U) ℝ)
    (N : Gauge U) (M : Gauge (∀ i, S i)) (v : X → V → ℝ) (u : X → U → ℝ)
    (w : X → ∀ j, W j → ℝ) (t : X → ∀ i, S i → ℝ)
    (ha : Op A R) (hn : N.cost R (K^(10*gaugeRate α))) (hm : M.cost R (K^(10*gaugeRate α)))
    (hp : ∀ x, 0 < μ x → vnorm (v x) ≤ 1 ∧ N.adm (u x) ∧
      (∀ j, vnorm (w x j) ≤ 1) ∧ (∀ i, vnorm (t x i) ≤ 1) ∧ M.adm (product (t x)))
    (hr : Regular μ K α v u w t)
    (ht : τ ≤ |ScaleCuts.discrepancy μ A v u w t|) :
    ∃ (ν : Law X) (u' : U → ℝ) (w' : X → ∀ j, W j → ℂ) (t' : X → ∀ i, S i → ℂ),
      Shift μ ν (K^(base/2)) ∧ N.adm u' ∧
      (∀ x, 0 < ν x → (∀ j, cnorm (w' x j) ≤ 1) ∧
        (∀ i, cnorm (t' x i) ≤ 1) ∧ M.admC (product (t' x))) ∧
      (∀ j, Stable ν K (fun x => w' x j)) ∧ Stable ν K (fun x => product (t' x)) ∧
      precision C D R ξ τ (Fintype.card I) (Fintype.card J) <
        ‖witness ν A v u' w' t'‖ := by
  have h := he (X := X) (W := W) (S := S) hb.hk hb.hd hb.hr hb.hξ hb.hξ'
    hb.ht hb.ht' hb.large hV hU
  have eqJ : (fun a b : J => Classical.propDecidable (a=b)) =
      (inferInstance : DecidableEq J) := Subsingleton.elim _ _
  have eqI : (fun a b : I => Classical.propDecidable (a=b)) =
      (inferInstance : DecidableEq I) := Subsingleton.elim _ _
  rw [eqJ,eqI] at h
  exact h hW μ A N M v u w t ha.bound hn hm hp hr ht

end LogRank.ScaleModel
