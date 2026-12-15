module
public import LogRank.ScaleTerminal.Bins

/-! Dimension and second-moment estimates for the simultaneous spectral decomposition. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleTerminal
open ScaleModel Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleFock
open scoped Classical Matrix Kronecker


namespace Spectral
variable {X U : Type} [Fintype X] [Fintype U]
  {μ : Law X} {u : X → U → ℝ} {n : ℕ} {T D : ℝ} (S : Spectrum μ u)

def region (T : ℝ) (t : Bin n) : Finset U :=
  univ.filter fun z => Bin.classify n T (S.mass z) = t

def part (T : ℝ) (t : Bin n) (x : X) :=
  S.proj (region S T t) *ᵥ u x

lemma bdd (hu : Bdd μ u 1) (T : ℝ) (t : Bin n) :
    Bdd μ (part S T t) 1 :=
  fun x hx => (vnorm_small (S.proj_op _).small _).trans (hu x hx)

lemma sum (T : ℝ) (n : ℕ) (x : X) : ∑ t : Bin n, part S T t x = u x := by
  unfold part
  rw [← sum_mulVec]
  have he : (∑ t : Bin n, S.proj (region S T t)) = 1 := by
    refine Eq.trans ?_ (S.proj_sum (fun z => Bin.classify n T (S.mass z)))
    refine sum_congr rfl fun t _ => ?_
    congr 1
    ext z
    simp [region]
  rw [he,one_mulVec]

lemma scalar {K a : ℝ} (h : Scalar μ K a u) (T : ℝ) (t : Bin n) :
    Scalar μ K a (part S T t) := (S.proj_op _).scalar h

lemma spread (hu : Bdd μ u 1) (hT : 0 < T) (t : Bin n) :
    Spread μ (part S T t) (T^Bin.index t)⁻¹ := by
  cases t with
  | none =>
    simpa [Bin.index,Bin.grade] using (bdd S hu T (none : Bin n)).spread
  | some j =>
    exact S.proj_spread _ (by positivity) fun z hz => Bin.upper (mem_filter.mp hz).2

lemma size (hu : Bdd μ u 1) (hT : 0 < T) (hD : 1 ≤ D)
    (hd : (Fintype.card U:ℝ) ≤ D*T^n) (j : Fin (n-9)) :
    (Fintype.card (region S T (some j : Bin n)) : ℝ) ≤ D*T^(j.val+10) := by
  by_cases hj : j.val+10 < n
  · have h : (Fintype.card (region S T (some j : Bin n)) : ℝ) ≤ T^(j.val+10) :=
      S.card_le _ (by positivity) (fun z hz => Bin.lower (mem_filter.mp hz).2 hj) hu
    exact h.trans (le_mul_of_one_le_left (by positivity) hD)
  · rw [show j.val+10 = n by omega]
    exact (Nat.cast_le.mpr (Fintype.card_le_of_injective _ Subtype.val_injective)).trans hd

lemma heavy (hn : 10 ≤ n) (hu : Bdd μ u 1) (hT : 0 < T) :
    (Fintype.card (region S T (none : Bin n)) : ℝ) ≤ T^9 :=
  S.card_le _ (by positivity) (fun z hz => Bin.heavy hn (mem_filter.mp hz).2) hu

lemma heavy_variance {a : ℝ}
    (hn : 10 ≤ n) (hu : Bdd μ u 1) (hT : 0 < T) (ha : 0 ≤ a)
    (h : Spread μ (fun x => u x - mean μ u) a) :
    let v := part S T (none : Bin n)
    μ.E (fun x => vnorm (v x - mean μ v)^2) ≤ T^9*a := by
  let s := region S T (none : Bin n)
  have ht := h.rank_bound ha (S.basis_op s).transpose
  refine le_trans ?_ (le_trans ht ?_)
  · apply μ.E_mono
    intro x _
    change vnorm (S.proj s *ᵥ u x - mean μ (fun x => S.proj s *ᵥ u x))^2 ≤ _
    rw [mean_matrix,← Matrix.mulVec_sub,S.proj_apply]
    exact pow_le_pow_left₀ (vnorm_nn _) (vnorm_small (S.basis_op s).small _) _
  · rw [one_pow,mul_one,mul_comm]
    exact mul_le_mul_of_nonneg_right (heavy S hn hu hT) ha

lemma heavy_prob {a ζ : ℝ}
    (hn : 10 ≤ n) (hu : Bdd μ u 1) (hT : 0 < T) (ha : 0 ≤ a)
    (h : Spread μ (fun x => u x - mean μ u) a) (hζ : 0 < ζ) :
    let v := part S T (none : Bin n)
    μ.prob (fun x => ζ < vnorm (v x - mean μ v)) ≤ T^9*a/ζ^2 := by
  intro v
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact (Stretched.prob_markov μ (fun x => sq_nonneg (vnorm (v x - mean μ v))) _
    (fun _ _ hx => pow_le_pow_left₀ hζ.le hx.le _)).trans (heavy_variance S hn hu hT ha h)

end Spectral
end LogRank.ScaleTerminal
