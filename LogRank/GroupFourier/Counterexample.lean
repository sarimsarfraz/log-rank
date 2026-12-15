module

public import LogRank.GroupFourier.Cost
public import LogRank.GroupClosure.Model

/-!
# The finite-group inverse statement and a hypothetical failure

A single unbounded sequence at fixed exponent would supply the probability
laws, uniformly small atoms and vanishing resampling costs of the closure
argument. The image parameter can vary freely along this sequence.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Finset Filter
namespace LogRank

open GroupEntropy GroupEntropy.Table GroupTests

def GroupInverse : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ C : ℝ, 1 ≤ C ∧
    ∀ (K B : ℝ), 1 ≤ K → 0 ≤ B →
    ∀ (G A : Type) [Group G] [Fintype G] [Fintype A] (P : Table G A) (f : G → Bool),
      ((∑ a ∈ P.active (value f), P.dim a : ℕ) : ℝ) ≤ K ^ d →
      P.SmallImages (P.active (value f)) B →
      P.NoFold (P.probability f) (P.active (value f)) K B →
      P.magnitude (value f) ≤ C

namespace GroupClosure

private lemma inv_error {x : ℝ} {i : ℕ} (h : (i : ℝ) + 2 ≤ x) :
    x⁻¹ ≤ error i := by
  rw [error, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

private lemma inv_sq_error {x : ℝ} {i : ℕ} (h : (i : ℝ) + 2 ≤ x) :
    x⁻¹ ^ 2 ≤ error i := by
  have he := inv_error h
  have he' : error i ≤ 1 := by
    unfold error
    exact div_le_self zero_le_one (by simp)
  rw [sq]
  exact (mul_le_of_le_one_right (inv_nonneg.mpr (by linarith [Nat.cast_nonneg (α := ℝ) i]))
    (he.trans he')).trans he

theorem model_of_failure (h : ¬ GroupInverse) :
    ∃ X : Model, ∃ D : ∀ i, Data (X.P i) (X.p i),
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U, (D i).cost ≤ ε := by
  unfold GroupInverse at h
  push Not at h
  obtain ⟨d,hd,h⟩ := h
  have witness (i : ℕ) : ∃ s : Sample d i, ∃ D : Data s.P s.p, D.cost ≤ 5 * error i := by
    have hi : 1 ≤ (i:ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) i]
    have hi' : (i:ℝ) + 2 ≤ ((i:ℝ) + 2) ^ d := by
      simpa using pow_le_pow_right₀ hi hd
    obtain ⟨K,B,hk,hb,G,A,_,_,_,P,f,hsize,himg,hnf,hL⟩ :=
      h (((i:ℝ) + 2) ^ d) (hi.trans hi')
    have hscale : (i:ℝ) + 2 ≤ K := by
      by_contra! hlt
      have hle := P.magnitude_le f
      rw [← Nat.cast_sum] at hle
      exact hL.not_ge (hle.trans (hsize.trans
        (pow_le_pow_left₀ (zero_le_one.trans hk) hlt.le d)))
    have hl := hi'.trans hL.le
    have ha (a : A) : P.probability f a ≤ error i := by
      by_cases ht : a = P.triv
      · subst a
        have hw : P.weight (value f) P.triv ≤ 1 := by simpa using P.weight_sign f P.triv
        unfold probability
        refine le_trans (div_le_div_of_nonneg_right hw (P.magnitude_pos f).le) ?_
        rw [one_div]
        exact inv_error hl
      exact (P.atom_bound himg hnf (P.probability_law f)
        (fun a => (P.active_iff f a).mpr) hb hk ht).trans (inv_error hscale)
    refine ⟨{ G := G, A := A, P := P, p := P.probability f, S := P.active (value f)
              K := K, B := B, law := P.probability_law f, supp := P.active_iff f
              scale := hscale, hB := hb, size := hsize, images := himg, flat := hnf
              small := ha }, P.data f, ?_⟩
    refine (P.cost_bound f himg hnf hk hb).trans ?_
    linarith only [inv_error hscale, inv_sq_error hl]
  choose s D hD using witness
  refine ⟨⟨d,hd,s⟩,D,fun ε hε => ?_⟩
  filter_upwards [eventually_small_error (show 0 < ε / 5 by positivity)] with i hi
  exact (hD i).trans (by linarith)

end GroupClosure
end LogRank
