module
public import LogRank.TangentShift.Spec

/-! Trace norm stability by a single maximizing scalar test. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentShift
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleTransfer ScaleAlgebra ScaleNuclear CubeJets
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X V U : Type} [Fintype X] [Fintype V] [Fintype U] {μ ν : Law X}
  {K a σ : ℝ} {v : X → V → ℝ}

lemma bounded_quad {A : Mat V} {x : V → ℝ} (h : Small A) (hx : vnorm x ≤ 1) :
    |quad A x| ≤ 1 := by
  apply (dot_bound _ _).trans
  exact (mul_le_of_le_one_right (vnorm_nn _) ((vnorm_small h _).trans hx)).trans hx

theorem nuclear_change : NuclearChange := by
  intro X V _ _ μ ν K a σ v hK hσ ha _ hs hc hv hn
  obtain ⟨T,ht,he⟩ := ScaleNuclear.polar (second ν v - second μ v)
  have hh := (hc _ ht.transpose).stable
    (fun x hx => (bounded_quad ht.transpose (hv x hx)).trans (by norm_num : (1:ℝ) ≤ 4))
    hK hσ ha ((div_le_div_of_nonneg_right (by norm_num : (192:ℝ) ≤ 10^6) hσ.le).trans hs) hn
  rw [← he,ip_comm,ip,Matrix.mul_sub,trace_sub,← trace_second,← trace_second]
  exact (le_abs_self _).trans hh

end LogRank.TangentShift
