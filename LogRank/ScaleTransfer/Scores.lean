module

public import LogRank.ScaleTransfer.ScoreData

/-!
# The squared response to a signed list

A close pair of signals has close squared responses, uniformly on the
specified finite set of first inputs. For each sign vector we choose
a common word and use the same word for the mixed observation.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {H G I : Type} [Fintype H] [Fintype G]
  {Y : Gauge G} {M R a σ ρ δ : ℝ} {t n : ℕ} {x : I → H → ℝ}
  {v : H → ℝ} {y : G → ℝ} {Z : H × G → ℝ}

def response (v : H → ℝ) (y : G → ℝ) (Z : H × G → ℝ) := prodVec v y ⬝ᵥ Z

lemma response_bound (hv : vnorm v ≤ 1) (hy : vnorm y ≤ 1)
    (hz : vnorm Z ≤ R) : |response v y Z| ≤ R :=
  (dot_bound _ _).trans ((mul_le_of_le_one_left (vnorm_nn _)
    (by rw [vnorm_prod]; exact (mul_le_of_le_one_left (vnorm_nn _) hv).trans hy)).trans hz)

lemma response_approx (hv : vnorm v ≤ 1) (hz : vnorm Z ≤ M)
    {z : G → ℝ} (hy : vnorm (z-y) ≤ ρ) :
    |z ⬝ᵥ slice v Z - response v y Z| ≤ ρ*M := by
  have he := (slice_norm v Z).trans ((mul_le_of_le_one_left (vnorm_nn _) hv).trans hz)
  rw [response,slice_dot,← sub_dotProduct]
  exact (dot_bound _ _).trans (mul_le_mul hy he (vnorm_nn _) ((vnorm_nn _).trans hy))

def score (Y : Gauge G) (F : Directions G t) (Z : H × G → ℝ) (v : H → ℝ) :=
  univ.sup' univ_nonempty (fun b => response v (direction Y F b) Z ^ 2)

lemma score_le {F : Directions G t}
    (h : ∀ b, response v (direction Y F b) Z ^ 2 ≤ R) : score Y F Z v ≤ R :=
  sup'_le _ _ fun b _ => h b

lemma le_score (Y : Gauge G) (F : Directions G t) (Z : H × G → ℝ)
    (v : H → ℝ) (b : Signs t) :
    response v (direction Y F b) Z ^ 2 ≤ score Y F Z v :=
  le_sup' (fun l => response v (direction Y F l) Z ^ 2) (mem_univ b)

lemma score_nn (Y : Gauge G) (F : Directions G t) (Z : H × G → ℝ)
    (v : H → ℝ) : 0 ≤ score Y F Z v :=
  (sq_nonneg _).trans (le_score Y F Z v (fun _ => false))

lemma score_bound (Y : Gauge G) (F : Directions G t) (hv : vnorm v ≤ 1)
    (hz : vnorm Z ≤ R) : |score Y F Z v| ≤ R^2 := by
  rw [abs_of_nonneg (score_nn _ _ _ _)]
  exact score_le fun b => by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (response_bound hv (direction_adm Y F b).1 hz) _

lemma close_squares {x y u v r : ℝ}
    (hx : |x| ≤ M) (hy : |y| ≤ M)
    (hu : |u-x| ≤ r) (hv : |v-y| ≤ r) (hh : |u-v| ≤ σ) :
    x^2 ≤ y^2 + 2*M*(2*r+σ) := by
  have hd : |x-y| ≤ 2*r+σ := by
    rw [abs_le]
    obtain ⟨l₁,l₂⟩ := abs_le.mp hu
    obtain ⟨m₁,m₂⟩ := abs_le.mp hv
    obtain ⟨n₁,n₂⟩ := abs_le.mp hh
    constructor <;> linarith
  have hs := (abs_add_le x y).trans ((add_le_add hx hy).trans_eq (two_mul M).symm)
  rw [← sub_le_iff_le_add',sq_sub_sq]
  exact (le_abs_self _).trans ((abs_mul _ _).le.trans
    (mul_le_mul hs hd (abs_nonneg _) ((abs_nonneg _).trans hs)))

structure ScoreFit (M a σ ρ δ : ℝ) (n : ℕ) : Prop extends StepFit M a σ where
  count : 2 < (n:ℝ)*(a*σ)
  radius : 0 ≤ ρ
  distance : 20*σ*M ≤ ρ^2
  error : 2*M*(2*(ρ*M)+σ) ≤ δ

variable {d d' : ScoreData H G t R}

theorem score_close (h : ScoreFit M a σ ρ δ n)
    (hY : ∀ j, Bound (Y.B j) M) (ht : (t:ℝ) ≤ M) (hr : R ≤ M)
    (hx : ∀ i, vnorm (x i) ≤ 1)
    (hc : ∀ i : ScoreIndex Y I t n,
      |quad (scoreOp Y a x i) d.vec - quad (scoreOp Y a x i) d'.vec| ≤ σ) (k : I) :
    score Y d.F d.Z (x k) ≤ score Y d'.F d'.Z (x k) + δ := by
  apply score_le
  intro b
  have hh (w : Word Y n) j :
      |over Y (run Y a w) (signedSum d.F b) j -
        over Y (run Y a w) (signedSum d'.F b) j| ≤ σ := by
    simpa only [op_observe] using hc (b,w,.inl j)
  obtain ⟨w,hw⟩ := common_word h.toStepFit hY ((signedSum_norm d.F b).trans ht)
    ((signedSum_norm d'.F b).trans ht) h.count hh
  have h₁ := (le_add_of_nonneg_right (distSq_nn _ _ _)).trans (hw.trans h.distance)
  have h₂ := (le_add_of_nonneg_left (distSq_nn _ _ _)).trans (hw.trans h.distance)
  have he := hc (b,w,.inr k)
  rw [op_pair,op_pair] at he
  have hv := hx k
  have hp := d.bound.trans hr
  have hp' := d'.bound.trans hr
  exact (close_squares (response_bound hv (direction_adm Y d.F b).1 hp)
    (response_bound hv (direction_adm Y d'.F b).1 hp')
    (response_approx hv hp (le_of_sq_le_sq h₁ h.radius))
    (response_approx hv hp' (le_of_sq_le_sq h₂ h.radius)) he).trans
    (add_le_add (le_score Y d'.F d'.Z _ b) h.error)

end LogRank.ScaleTransfer.Coord
