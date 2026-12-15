module
public import LogRank.TangentOptimize.Threshold

/-! A fixed program witness chosen before regularizing a family. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


structure ProgramTest (μ : Law X) (z : X → U × Y → ℝ) (K M δ : ℝ) where
  S : Type
  [fin : Fintype S]
  s : Signal μ S
  A : Matrix (Y × S) (U × S) ℝ
  dim : (Fintype.card S : ℝ) ≤ K^programCost M δ
  op : Op A M
  close : Bdd μ (fun x => z x - rotation A s.v (seed X U) x) (δ/4)

attribute [instance] ProgramTest.fin

variable {K M δ : ℝ} {z : X → U × Y → ℝ}

lemma Certificate.witness (h : Certificate μ z K M) (hd : 0 < δ) (hd' : δ ≤ 1) :
    Nonempty (ProgramTest μ z K M δ) := by
  obtain ⟨S,i,s,A,hc,ha,hb⟩ := h.2.2.2 (δ/4) (by positivity) (by linarith)
  rw [show M/(δ/4) = programCost M δ by unfold programCost; field_simp] at hc
  exact ⟨⟨S,s,A,hc,ha,hb⟩⟩

namespace ProgramTest
variable (t : ProgramTest μ z K M δ)

def approx := rotation t.A t.s.v (seed X U)

def signal {ν : Law X} (hν : ν.AC μ) : Signal ν t.S :=
  ⟨t.s.v,fun x hx => t.s.unit x (hν x hx)⟩

lemma transfer {C : Mat (U × Y)} (hc : Op C 1) {x : X} (hx : 0 < μ x)
    (h : vnorm (t.approx x - C *ᵥ t.approx x) ≤ δ/2) :
    vnorm (z x - C *ᵥ z x) ≤ δ := by
  have h₁ : vnorm (z x - t.approx x) ≤ δ/4 := t.close _ hx
  have h₂ := op_one hc h₁
  rw [show z x - C *ᵥ z x = (z x - t.approx x) + (t.approx x - C *ᵥ t.approx x) -
      C *ᵥ (z x - t.approx x) by rw [mulVec_sub]; abel]
  refine (vnorm_sub _ _).trans ?_
  exact (add_le_add (vnorm_add _ _) h₂).trans (by linarith only [h₁,h])

end ProgramTest

end LogRank.TangentOptimize
