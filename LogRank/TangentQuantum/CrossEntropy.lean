module
public import LogRank.TangentQuantum.Bessel

/-! A finite weighted logarithmic inequality for spectral transitions. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


lemma log_step {v w p : ℝ} (hv : 0 < v) (hw : 0 < w) (hp : 0 ≤ p) :
    p * log v - p * log w ≤ v * (p / w) - p := by
  have h := Real.log_le_sub_one_of_pos (div_pos hv hw)
  rw [Real.log_div hv.ne' hw.ne'] at h
  exact (show p * log v - p * log w = p * (log v - log w) by ring).trans_le
    ((mul_le_mul_of_nonneg_left h hp).trans_eq (by ring))

lemma sum_zero_term {f : S → ℝ} (h : ∀ i, 0 ≤ f i) (hz : ∑ i, f i = 0) (i : S) :
    f i = 0 := le_antisymm ((single_le_sum (f := f) (fun j _ => h j)
      (mem_univ i)).trans_eq hz) (h i)

variable [DecidableEq S] [DecidableEq V] (s : Signal μ S) (v : Signal μ V)

lemma spectral_log (w : S → V → ℝ)
    (hn : ∀ i j, 0 ≤ w i j)
    (hz : ∀ i, mass s i = 0 → ∀ j, w i j = 0)
    (hc : ∀ j, ∑ i, w i j = mass v j)
    (hr : ∀ i, ∑ j, w i j / mass v j ≤ 1) :
    ∑ i, (∑ j, w i j) * log (mass s i) ≤ -v.H := by
  have hu (i : S) (j : V) : w i j * log (mass s i) - w i j * log (mass v j) ≤
      mass s i * (w i j / mass v j) - w i j := by
    rcases (mass_nn s i).eq_or_lt with h|h
    · simp [hz i h.symm]
    rcases (mass_nn v j).eq_or_lt with h'|h'
    · have hh := sum_zero_term (f := fun t => w t j) (fun t => hn _ _)
        ((hc j).trans h'.symm) i
      simp [hh]
    exact log_step h h' (hn i j)
  have hl (i : S) :
      (∑ j, w i j) * log (mass s i) - ∑ j, w i j * log (mass v j) ≤
        mass s i - ∑ j, w i j := by
    have hh := sum_le_sum (s := univ) fun j _ => hu i j
    rw [sum_sub_distrib,sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hh
    exact hh.trans (sub_le_sub (mul_le_of_le_one_right (mass_nn s i) (hr i)) le_rfl)
  have h := sum_le_sum (s := univ) fun i _ => hl i
  rw [sum_sub_distrib,sum_sub_distrib,mass_sum,sum_comm (f := w),
    sum_comm (f := fun i j => w i j * log (mass v j))] at h
  simp only [← Finset.sum_mul, hc, mass_sum, sub_self] at h
  rw [Signal.H,State.H,neg_neg]
  exact sub_nonpos.mp h

end LogRank.TangentQuantum
