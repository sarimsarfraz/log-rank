module

public import LogRank.ScaleSample.Packing
public import LogRank.ScaleSample.Scalar

/-!
# One sample for all responses in a family of quadratic measurements
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

namespace Sampling

variable {I : Type} [Fintype I] {s : ℕ} {d S : ℝ}

lemma compare {μ : Law I} {f g : I → ℝ} {a : Fin s → I}
    (hs : 0 < (s:ℝ)) (hd : 1/S ≤ d) (hn : 0 ≤ d)
    (hf : ∀ i, f i ≤ g i + d) (hg : ∀ i, g i ≤ f i + d)
    (ha : (∑ l, g (a l))/(s:ℝ) ≤ μ.E g + 1/S) :
    (∑ l, f (a l))/(s:ℝ) ≤ μ.E f + 4*d := by
  have hh := μ.E_mono (fun i _ => hg i)
  rw [Law.E_add,Law.E_const] at hh
  have hsum := sum_le_sum (s := univ) fun l _ => hf (a l)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  refine (div_le_div_of_nonneg_right hsum hs.le).trans ?_
  rw [add_div,mul_div_cancel_left₀ _ hs.ne']
  linarith only [ha,hh,hn,hd]

end Sampling

/-- Average from a single tuple of supported labels. The additional
lower test has its own slot in the finite family. Closeness on the
measurements transfers the upper tests in both directions. -/
theorem finite_sample {Θ I V M : Type} [Fintype I] [Fintype V] [Fintype M]
    {S d ε : ℝ} {s : ℕ} (μ : Law I) (v : Θ → V → ℝ) (A : M → Mat V)
    (f : Θ → I → ℝ) (h : I → ℝ) (hS : 100 ≤ S) (hd : 1/S ≤ d) (he : 1/S ≤ ε)
    (hv : log (2 + (Fintype.card V : ℝ)) ≤ S) (ha : log (2 + (Fintype.card M : ℝ)) ≤ S)
    (hs : S^32 ≤ (s:ℝ)) (hu : ∀ θ, vnorm (v θ) ≤ 1) (hA : ∀ m, Small (A m))
    (hf : ∀ θ i, |f θ i| ≤ S) (hh : ∀ i, |h i| ≤ S)
    (hc : ∀ θ θ', (∀ m, |quad (A m) (v θ) - quad (A m) (v θ')| ≤ ε) →
      ∀ i, f θ i ≤ f θ' i + d) :
    ∃ a : Fin s → I, (∀ l, 0 < μ (a l)) ∧ (μ.E h - d ≤ (∑ l, h (a l))/(s:ℝ)) ∧
      ∀ θ, (∑ l, f θ (a l))/(s:ℝ) ≤ μ.E (f θ) + 4*d := by
  obtain ⟨B,hB,hnet⟩ := finite_packing v A hS he hv ha hu hA
  let g : Option B → I → ℝ
    | none => fun i => -h i
    | some x => f x
  have hg (j : Option B) (i : I) : |g j i| ≤ S := by
    cases j with
    | none => simpa [g] using hh i
    | some x => exact hf x i
  have hlog : log (Fintype.card (Option B)) ≤ S^10 := by
    rw [Fintype.card_option,Fintype.card_coe,Nat.cast_add,Nat.cast_one]
    exact (log_le_log (by positivity) (by linarith : (B.card : ℝ) + 1 ≤ 2 + B.card)).trans hB
  obtain ⟨a,ha',hav⟩ := Sampling.scalar μ g hS hs hg hlog
  refine ⟨a,ha',?_,?_⟩
  · have hl := hav none
    simp only [g,sum_neg_distrib,neg_div,Law.E_neg] at hl
    linarith only [hd,hl]
  intro θ
  obtain ⟨b,hb,heq⟩ := hnet θ
  have hp : 0 < S := by linarith
  have hs' : 0 < (s:ℝ) := (by positivity : 0 < S^32).trans_le hs
  exact Sampling.compare hs' hd ((by positivity : 0 ≤ 1/S).trans hd) (hc θ b heq)
    (hc b θ fun m => (abs_sub_comm _ _).trans_le (heq m)) (hav (some ⟨b,hb⟩))

#print axioms finite_sample

end LogRank.ScaleTransfer.Coord
