module
public import LogRank.TangentRun.Finish
public import LogRank.TangentFront.Start

/-! Initializing all invariants before the first block. -/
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

open TangentFront

/-- An actual finite coefficient array at the entrance to block j. -/
def Reached (X : Type) [Fintype X] (p : Plan) (K : ℝ) (D : ℕ) (P : Mat (V × V))
    {Θ : Mat V} (ht : Θ.PosSemidef) (j : ℕ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (μ : Law X) (r : ℝ) (F : X → Matrix (Mono W p.n) V ℝ),
    p.Window j r ∧ Control p K D (j*p.T) P μ F ∧ Regular p K r μ F ∧
      (2:ℝ)^j * (1/2) ≤ nuclear (weightedStack μ F * root ht)

include q hk hi

omit q in
lemma initial_control : Control p K D 0 P ν₀ (start p.n t) := by
  refine ⟨fun j _ => ?_,fun j _ x _ => ?_,fun k _ x _ => ?_⟩
  · apply (start_grade_width p.n ν₀ t j).mono
    by_cases h : j = 0
    · subst j
      rw [cap,ite_eq_left rfl,ite_eq_left rfl,limit_zero]
      exact hi.dim.trans (pow_le_pow_right₀ (by linarith only [hk]) (Nat.le_succ _))
    rw [ite_eq_right h]
    exact cap_nonneg _ hk _ _ _
  · rw [Checks.a_initial]
    cases j with
    | zero =>
      rw [start_bottom,start_norm]
      exact (pow_le_pow_left₀ (vnorm_nn _) (hi.t_bound x) 2).trans_eq (by norm_num)
    | succ j => rw [start_grades _ _ _ (by omega),fnorm_zero.mpr rfl]; norm_num
  · rw [start_bad _ _ _ hi.symm (hi.vanish x),Checks.b_initial]
    simp [TangentFock.grade,TangentFock.slice,fnorm,hs2]

include hreg

lemma initial : Reached X p K D P (second_psd μ₀ v) 0 := by
  have hc := initial_control (p := p) hk hi
  obtain ⟨ν,hν,hr⟩ := regularize q hk hreg (by norm_num : (0:ℝ) < 0.19)
    (by linarith only [q.sigma_small]) (Nat.zero_le _) hc
  refine ⟨Empty,inferInstance,ν,0.19,start p.n t,p.window_zero,?_,hr,?_⟩
  · simpa only [zero_mul] using hc.shift hν
  rw [pow_zero,one_mul,start_nuclear]
  exact hi.lower ν (hν.mono (q.first_cost hk))

end LogRank.TangentRun
