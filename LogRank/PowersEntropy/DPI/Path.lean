module
public import LogRank.PowersEntropy.DPI.Variational
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# A scalar path proof of data processing

Interpolate every pair of eigenvalues linearly and take weighted
logarithms. Terms meeting a singular endpoint have zero weight. The
mean value theorem then converts comparison of the variational maxima
to comparison of relative entropies without any regularization limit.
-/
@[expose] public section
noncomputable section
namespace LogRank.PowersEntropy.DPI
open Entropy Matrix Finset Real
open scoped Classical Matrix

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (ρ σ : State ι)

def path (t : ℝ) : ℝ :=
  ∑ i, ∑ j, weight ρ σ i j * log (den t (ρ.eigen i) (σ.eigen j))

def slope (t : ℝ) : ℝ :=
  ∑ i, ∑ j, weight ρ σ i j * ((σ.eigen j - ρ.eigen i) / den t (ρ.eigen i) (σ.eigen j))

lemma path_rel : path ρ σ 0 - path ρ σ 1 = ρ.rel σ := by
  simp only [path,den,sub_zero,sub_self,zero_mul,one_mul,add_zero,zero_add,
    weighted_log_left,weighted_log_right,State.rel_eq]

lemma den_pos {t a b : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (ha : 0 < a) (hb : 0 < b) :
    0 < den t a b := by
  rcases ht.1.eq_or_lt with hz|hz
  · simp [den,← hz,ha]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) ha.le) (mul_pos hz hb)

lemma den_deriv (t a b : ℝ) :
    HasDerivAt (fun s => den s a b) (b-a) t := by
  have h := (((hasDerivAt_id t).const_sub 1).mul_const a).fun_add ((hasDerivAt_id t).mul_const b)
  simpa only [id,den,neg_mul,one_mul,neg_add_eq_sub] using h

variable {ρ σ} {t : ℝ}

lemma path_deriv (h : ρ.AC σ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    HasDerivAt (path ρ σ) (slope ρ σ t) t := by
  unfold path slope
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
  by_cases hw : weight ρ σ i j = 0
  · simp only [hw,zero_mul]
    exact hasDerivAt_const t 0
  obtain ⟨ha,hb⟩ := weight_pos h hw
  exact ((den_deriv t _ _).log (den_pos ht ha hb).ne').const_mul _

lemma path_slope_eq (h : ρ.AC σ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    t * slope ρ σ t = 1 - resolvent ρ σ t := by
  rw [slope,resolvent,← weight_sum ρ σ]
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hw : weight ρ σ i j = 0
  · simp [hw]
  obtain ⟨ha,hb⟩ := weight_pos h hw
  have hn := (den_pos ht ha hb).ne'
  field_simp
  unfold den
  ring

theorem dpi_of_resolvent {a b : State κ} (h : ρ.AC σ) (hg : a.AC b)
    (hv : ∀ t : ℝ, 0 < t → t < 1 → resolvent a b t ≤ resolvent ρ σ t) :
    a.rel b ≤ ρ.rel σ := by
  let f := fun s => path a b s - path ρ σ s
  have hd (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
      HasDerivAt f (slope a b x - slope ρ σ x) x :=
    (path_deriv hg hx).sub (path_deriv h hx)
  have hm : MonotoneOn f (Set.Icc (0:ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun x hx =>
      (hd x hx).continuousAt.continuousWithinAt) (fun x hx =>
        (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have hi := interior_subset hx
    rw [interior_Icc] at hx
    rw [(hd x hi).deriv]
    apply nonneg_of_mul_nonneg_right _ hx.1
    rw [mul_sub,path_slope_eq hg hi,path_slope_eq h hi]
    linarith only [hv x hx.1 hx.2]
  have hh := hm (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  rw [← path_rel,← path_rel]
  unfold f at hh
  linarith only [hh]

theorem dpi_of_value {a b : State κ} (h : ρ.AC σ) (hg : a.AC b)
    (hv : ∀ (t : ℝ), 0 < t → t < 1 → ∀ Y : Mat κ,
      ∃ X : Mat ι, value a b t Y ≤ value ρ σ t X) :
    a.rel b ≤ ρ.rel σ := by
  apply dpi_of_resolvent h hg
  intro t ht ht'
  obtain ⟨Y,hY⟩ := attained a b ht ht'
  obtain ⟨X,hX⟩ := hv t ht ht' Y
  rw [← hY]
  exact hX.trans (value_le ρ σ ht ht' X)

end LogRank.PowersEntropy.DPI
