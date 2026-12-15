module

public import LogRank.ScaleTransfer.SamplingSizes
public import LogRank.ScaleSample.Finite

/-!
# A sample for every signed list and functional

The sample is selected before the violating tuple or the violating
functional is known. It also preserves one prescribed lower score.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {H G I : Type} [Fintype H] [Fintype G] [Fintype I] {Y : Gauge G}
  {M t s : ℕ} {R : ℝ}

def UniformSample (μ : Law I) (x : I → H → ℝ) (Y : Gauge G)
    (t : ℕ) (R δ : ℝ) (a : Fin s → I) : Prop :=
  ∀ (F : Directions G t) (Z : H × G → ℝ), vnorm Z ≤ R →
    (∑ l, score Y F Z (x (a l))) / (s:ℝ) ≤ μ.E (fun i => score Y F Z (x i)) + 4*δ

theorem sample_scores (μ : Law I) (x : I → H → ℝ) (g : I → ℝ)
    (hM : 100 ≤ (M:ℝ)) (hr : R ≤ M)
    (hH : logCard H ≤ M) (hG : logCard G ≤ M)
    (hI : logCard I ≤ M) (hY : logCard Y.J ≤ M)
    (ht : (t:ℝ) ≤ M) (hs : (M:ℝ)^2048 ≤ s)
    (hB : ∀ j, Bound (Y.B j) R) (hx : ∀ i, vnorm (x i) ≤ 1)
    (hg : ∀ i, |g i| ≤ R) :
    ∃ a : Fin s → I, (∀ l, 0 < μ (a l)) ∧
      μ.E g - 1/M ≤ (∑ l, g (a l))/(s:ℝ) ∧ UniformSample μ x Y t R (1/M) a := by
  have hp : 0 < (M:ℝ) := by linarith
  have hu : 1 ≤ (M:ℝ) := by linarith
  have hb : ∀ j, Bound (Y.B j) M := fun j => (hB j).mono hr
  let v := fun d : ScoreData H G t R => ((M:ℝ)^2)⁻¹ • d.vec
  let A := fun i : ScoreIndex Y I t (M^50) =>
    ((M:ℝ)^4)⁻¹ • scoreOp Y (1/(M:ℝ)^32) x i
  let f := fun (d : ScoreData H G t R) i => score Y d.F d.Z (x i)
  have h₆₄ := le_self_pow₀ hu (by decide : 64 ≠ 0)
  have hv : ∀ d, vnorm (v d) ≤ 1 := by
    intro d
    rw [show v d = _ from rfl,vnorm_scale,abs_of_pos (by positivity),
      inv_mul_le_iff₀ (by positivity),mul_one]
    exact d.vec_norm hM ht hr
  have ha : ∀ i, Small (A i) := fun i =>
    (scoreOp_bound (score_params hM).toStepFit hb ht hx i).contract (by positivity)
  have hf : ∀ d i, |f d i| ≤ (M:ℝ)^64 := fun d i =>
    (score_bound Y d.F (hx i) (d.bound.trans hr)).trans (pow_le_pow_right₀ hu (by decide))
  have hc : ∀ d d', (∀ i, |quad (A i) (v d) - quad (A i) (v d')| ≤ 1/(M:ℝ)^24) →
      ∀ i, f d i ≤ f d' i + 1/M :=
    fun _ _ hi => score_close (score_params hM) hb ht hr hx (fun j => quad_unscale hp (hi j))
  have hε := one_div_le_one_div_of_le (by positivity : 0 < (M:ℝ)^24)
    (pow_le_pow_right₀ hu (by decide : 24 ≤ 64))
  obtain ⟨a,ha',he,hf'⟩ := finite_sample μ v A f g (hM.trans h₆₄)
    (one_div_le_one_div_of_le hp h₆₄) hε
    (score_space_size hM hH hG ht) (score_index_size hM hI hY ht)
    (s := s) (by rw [← pow_mul]; exact hs) hv ha hf
    (fun i => (hg i).trans (hr.trans h₆₄)) hc
  exact ⟨a,ha',he,fun F Z hz => hf' ⟨F,Z,hz⟩⟩

#print axioms sample_scores

end LogRank.ScaleTransfer.Coord
