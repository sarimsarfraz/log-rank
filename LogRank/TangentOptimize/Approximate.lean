module
public import LogRank.TangentOptimize.Tests
public import LogRank.TangentOptimize.List

/-! The rotation estimate on a test program after regularization. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


namespace Batch
variable {n : ℕ} {K D M δ α σ : ℝ} (p : Batch K D M δ α σ n)
include p
local notation "N" => prepSize K D M δ
local notation "P" => programCost M δ

lemma approximate (hu : 0 < Fintype.card U) (hU : (Fintype.card U : ℝ) ≤ K^(5*D))
    (hY : (Fintype.card Y : ℝ) ≤ K^(5*D)) {z : X → U × Y → ℝ} (t : ProgramTest μ z K M δ)
    {ν : Law X} (hν : ν.AC μ) (hs : Scalar ν K α (unitTriple t.s))
    (hm : Mixed ν K α (unitPair t.s) t.s.v) :
    ∃ C : Mat (U × Y), Admissible C (testBound K D M δ (threshold n)) ∧
      ν.E (fun x => vnorm (t.approx x - C *ᵥ t.approx x)^2) ≤ (P⁻¹)^2 := by
  have hr := TangentQuantum.rotations (le_refl 256) (t.signal hν)
    (fun _ (_ : Unit) => (1:ℝ)) (column U) t.A p.base p.dim5 p.ap
    (by linarith only [p.rate']) p.m1 (inv_pos.mpr p.pp)
    (inv_le_one_of_one_le₀ p.p1) p.copies p.allowed hu hU hY
    (t.dim.trans p.program_dim) ((column_adm hu).mono p.m1) t.op (unit_bdd ν) hs hm
  rw [column_apply X U] at hr
  obtain ⟨C,hc,_,hh⟩ := hr
  refine ⟨C,hc.mono p.price,?_⟩
  exact (rms_sq ν _).symm.trans_le (pow_le_pow_left₀ (rms_nn _ _) hh 2)

end Batch

end LogRank.TangentOptimize
