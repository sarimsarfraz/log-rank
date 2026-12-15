module
public import LogRank.PPTWeighted.Convergence
public import LogRank.PPTWeighted.Spec
public import LogRank.PPTEntropy.Factor

/-!
# Subsequences and upper semicontinuity of prescribed-marginal bounds
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Weighted
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open Filter Topology

variable {X I J : Type} [Fintype X] [Fintype I] [Fintype J]

theorem array_compact (A : ℕ → X → Mat J) (ha : ∀ n x i j, ‖A n x i j‖ ≤ 1) :
    ∃ (B : X → Mat J) (f : ℕ → ℕ), StrictMono f ∧
      ∀ x, Converges (fun n => A (f n) x) (B x) := by
  let a : ℕ → X → J → J → ℂ := fun n x i j => A n x i j
  have h (n : ℕ) : a n ∈ Metric.closedBall 0 1 := by
    rw [Metric.mem_closedBall,dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun x =>
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i =>
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ha n x i j
  obtain ⟨b,_,f,hf,ht⟩ := (isCompact_closedBall _ _).tendsto_subseq h
  exact ⟨fun x => of (b x),f,hf,fun x i j =>
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ht x) i) j⟩

lemma factor_norm [DecidableEq J] (G : State J) (i j : J) : ‖G.factor i j‖ ≤ 1 := by
  have hi : ‖G.factor i j‖^2 ≤ G.eig j := by
    rw [← G.factor_cols]
    exact single_le_sum (f:=fun i => ‖G.factor i j‖^2) (fun _ _ => sq_nonneg _) (mem_univ _)
  have hj : G.eig j ≤ 1 := by
    rw [← G.eig_sum]
    exact single_le_sum (f:=G.eig) (fun _ _ => G.eig_nonneg _) (mem_univ _)
  exact le_of_sq_le_sq (by simpa using hi.trans hj) zero_le_one

theorem state_compact (σ : ℕ → X → State J) :
    ∃ (γ : X → State J) (f : ℕ → ℕ), StrictMono f ∧
      ∀ x, Converges (fun n => (σ (f n) x).A) (γ x).A := by
  obtain ⟨B,f,hf,ht⟩ := array_compact (fun n x => (σ n x).factor)
    (fun _ _ _ _ => factor_norm _ _ _)
  have h (x : X) : Converges (fun n => (σ (f n) x).A) (B x * (B x)ᴴ) := by
    simpa only [State.factor_right] using (ht x).mul (ht x).adj
  have htr (x : X) : (B x * (B x)ᴴ).trace = 1 := by
    have hl := (h x).trace
    simp only [State.tr] at hl
    exact tendsto_nhds_unique hl tendsto_const_nhds
  exact ⟨fun x => ⟨_,posSemidef_self_mul_conjTranspose (B x),htr x⟩,f,hf,h⟩

variable {μ : Law X} {ρ : X → State I} {M : Mat J} {B D : ℝ} {W : Mat (I × J)}

theorem moment_eventually (h : Moment μ ρ M W B) (hd : B^2 < D^2)
    {ρ' : ℕ → X → State I} {M' : ℕ → Mat J}
    (hρ : ∀ x, Converges (fun n => (ρ' n x).A) (ρ x).A) (hm : Converges M' M) :
    ∀ᶠ n in atTop, Moment μ (ρ' n) (M' n) W D := by
  by_contra hc
  have hbad := frequently_atTop.mp (not_eventually.mp hc)
  unfold Moment at hbad
  push Not at hbad
  choose a ha γ hγ hgt using hbad
  have ha' : Tendsto a atTop atTop := tendsto_atTop_mono ha tendsto_id
  obtain ⟨γ₀,f,hf,ht⟩ := state_compact γ
  have haf := ha'.comp hf.tendsto_atTop
  have he : (mean μ γ₀).A = M := by
    have hl := mean_tendsto μ (σ := fun n => γ (f n)) ht
    simp only [hγ] at hl
    exact hl.unique (hm.comp haf)
  have hs (x : X) := score_tendsto (ρ := fun n => ρ' (a (f n)) x)
    (σ := fun n => γ (f n) x) (W*W) ((hρ x).comp haf) (ht x)
  have hlim := tendsto_finsetSum univ fun x _ => (hs x).const_mul (μ x)
  have hle : D^2 ≤ μ.E (fun x => score (W*W) (ρ x) (γ₀ x)) :=
    ge_of_tendsto hlim (Eventually.of_forall fun n => (hgt (f n)).le)
  exact hd.not_ge (hle.trans (h γ₀ he))

end LogRank.PPT.Weighted
