module

public import LogRank.ScaleSample.Concentrate

/-!
# Bounding every finite separated family by a likelihood ratio
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

namespace Packing

variable {Θ X M V : Type} [Fintype X] [Fintype M] [Fintype V] {S ε n : ℝ}

/-- Separation in the maximum distance of the measured coordinates. -/
def Separated (v : Θ → V → ℝ) (A : M → Mat V) (ε : ℝ) (B : Finset Θ) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, (∀ m, |quad (A m) (v x) - quad (A m) (v y)| ≤ ε) → x = y

lemma survivor [Nonempty X] {ν : Law X} {G : X → Prop}
    (hν : Change (Law.uniform X) ν (S^8)) (hg : 1/2 ≤ ν.prob G)
    (hu : ∀ x y, G x → G y → x = y) : (Fintype.card X : ℝ) ≤ 2 * exp (S^8) := by
  have hx : ∃ x, G x := by
    by_contra! h
    norm_num [Law.prob,h] at hg
  obtain ⟨x,hx⟩ := hx
  have hp : (Law.uniform X).prob G ≤ 1 / Fintype.card X := by
    refine ((Law.uniform X).prob_mono (Q := fun y => y = x) (fun y hy => hu _ _ hy hx)).trans_eq ?_
    simp [Law.prob,Law.uniform_apply]
  have hh := (hg.trans (hν.prob G)).trans (mul_le_mul_of_nonneg_left hp (exp_pos _).le)
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at hh
  linarith only [hh]

lemma log_size (hS : 100 ≤ S) (hn : 0 ≤ n) (hc : n ≤ 2 * exp (S^8)) :
    log (2+n) ≤ S^10 := by
  have hs : 2 ≤ S := by linarith
  have ht : 1 ≤ exp (S^8) := one_le_exp_iff.mpr (by positivity)
  have hh : 2 + n ≤ 4 * exp (S^8) := by linarith only [hc,ht]
  refine (log_le_log (by positivity) hh).trans ?_
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp]
  have h₄ := Fits.small hs (log_nonneg (by norm_num : (1:ℝ) ≤ 4))
    ((log_le_self (by norm_num)).trans (by linarith : (4:ℝ) ≤ S))
  exact (h₄.add ((Fits.self hs).pow 8)).upper (by decide)

variable {v : Θ → V → ℝ} {A : M → Mat V} {B : Finset Θ}

omit [Fintype M] in
lemma Separated.unique (hb : Separated v A ε B) (r : M → ℝ)
    (x y : B) (hx : ∀ m, |quad (A m) (v x) - r m| ≤ ε/2)
    (hy : ∀ m, |quad (A m) (v y) - r m| ≤ ε/2) : x = y := by
  refine Subtype.ext (hb _ x.property _ y.property fun m => ?_)
  refine (abs_sub_le _ (r m) _).trans ?_
  rw [abs_sub_comm (r m)]
  linarith only [hx m,hy m]

lemma Separated.bound (hb : Separated v A ε B) (hS : 100 ≤ S) (he : 1/S ≤ ε)
    (hv : log (2 + (Fintype.card V : ℝ)) ≤ S) (ha : log (2 + (Fintype.card M : ℝ)) ≤ S)
    (hu : ∀ θ, vnorm (v θ) ≤ 1) (hA : ∀ m, Small (A m)) :
    log (2 + (B.card : ℝ)) ≤ S^10 := by
  refine log_size hS (by positivity) ?_
  rcases B.eq_empty_or_nonempty with he | hne
  · rw [he,card_empty,Nat.cast_zero]
    positivity
  have hB : Nonempty B := nonempty_coe_sort.mpr hne
  obtain ⟨ν,hν,r,hg⟩ := concentrate (Law.uniform B) (fun x => v x) A hS he hv ha
    (fun x => hu x) hA
  simpa only [Fintype.card_coe] using survivor hν hg (hb.unique r)

end Packing
end LogRank.ScaleTransfer.Coord
