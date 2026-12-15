module
public import LogRank.TangentRun.Initial

/-! Iteration forces a weighted trace norm larger than its uniform upper bound. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentRun
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open CubePower ScaleNuclear TangentAlgebra TangentSeed TangentFock TangentSpan TangentQuantum TangentArray TangentBudget ScaleTransfer
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X U V W I J Y : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype W]
    [Fintype I] [Fintype J] [Fintype Y]
    {μ ν ρ η : Law X} {p : Plan} {K C₀ C r s a d : ℝ} {D L₀ L B H J' l j : ℕ}

variable {F : X → Matrix I V ℝ} {P : Mat (V × V)}

open TangentCoarse (rate Test levels Search)
open TangentClip
variable [DecidableEq V] {Θ : Mat V} {ht : Θ.PosSemidef}

variable {μ₀ : Law Y} {v : Y → V → ℝ} {ν₀ : Law X} {t : X → V → ℝ}
    (q : Checks p K C₀ C D L₀ L B H J') (hk : 2 ≤ K) (hreg : Regularization J')
    (hi : TangentBalance.Initial μ₀ v ν₀ t P K C₀ D L₀)

variable (hsearch : Search C L B H)
include q hk hreg hi hsearch

theorem run_blocks (hj : j ≤ p.N) : Reached X p K D P (second_psd μ₀ v) j := by
  induction j with
  | zero => exact initial q hk hreg hi
  | succ j ih =>
    have hj' : j ≤ p.N := by omega
    obtain ⟨W,_,μ,r,F,hw,hc,hr,hn⟩ := ih hj'
    have hl : 1/2 ≤ nuclear (weightedStack μ F * root (second_psd μ₀ v)) :=
      (le_mul_of_one_le_left (by norm_num : (0:ℝ) ≤ 1/2) (one_le_pow₀
        (by norm_num : (1:ℝ) ≤ 2))).trans hn
    obtain ⟨g,hν,hg⟩ := TangentRun.prepare q hk hsearch hi hj' hw
      (Nat.mul_le_mul_right _ hj') hc hr hl
    have hslot : j*p.T+p.T ≤ p.N*p.T := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ hj
    obtain ⟨W',_,η,T,ht,hR,hg'⟩ := finish q hk hreg g hslot hi.small hi.trace hl
      (hc.shift hν) hg hj
    refine ⟨W',inferInstance,η,g.a-18*p.σ,T,hg,?_,hR,?_⟩
    · rw [Nat.succ_mul]
      exact ht
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left hn (by norm_num)).trans hg'

theorem impossible : False := by
  obtain ⟨W,_,μ,r,F,_,hc,_,hn⟩ := run_blocks q hk hreg hi hsearch (le_refl p.N)
  have hw := stack_le q.H_pos.le (hc.norm q le_rfl)
  have hm := root_bound (second_psd μ₀ v) hi.trace
  apply (not_le.mpr q.stop)
  exact hn.trans ((schatten' _ _).trans ((mul_le_mul hw hm (fnorm_nn _) q.H_pos.le).trans_eq
    (mul_comm _ _)))

end LogRank.TangentRun
