module

public import LogRank.ScaleTransfer.Stack
public import LogRank.ScaleTransfer.Growth

/-!
# Concentrating finitely many quadratic measurements
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

namespace Packing

variable {X M V : Type} [Fintype X] [Fintype M] [Fintype V] {S ε : ℝ}

/-- A lower bound on the probability of simultaneous success. -/
lemma simultaneous (ν : Law X) (g : M → X → ℝ) (t : ℝ) :
    1 ≤ ν.prob (fun x => ∀ m, |g m x| ≤ t) +
      ∑ m, ν.prob (fun x => t < |g m x|) := by
  simp only [Law.prob_E]
  rw [← Law.E_sum,← Law.E_add]
  refine ν.le_E_of_forall_le fun x _ => ?_
  have hn (i : M) (_ : i ∈ univ) : (0:ℝ) ≤ if t < |g i x| then 1 else 0 := by
    split <;> norm_num
  split
  · exact le_add_of_nonneg_right (sum_nonneg hn)
  rename_i h
  push Not at h
  obtain ⟨i,hi⟩ := h
  rw [zero_add]
  exact (ite_eq_left hi : (if t < |g i x| then (1:ℝ) else 0) = 1).symm.le.trans
    (single_le_sum hn (mem_univ i))

def scale (S : ℝ) := 16*S^3

lemma scale_pos (h : 100 ≤ S) : 0 < scale S := by
  have hs : 0 < S := by linarith
  unfold scale
  positivity

lemma tail_cost (h : 100 ≤ S) (he : 1/S ≤ ε)
    (hM : log (2 + (Fintype.card M : ℝ)) ≤ S) :
    Fintype.card M * (2 * exp (-(scale S ^ (1:ℝ)) * (ε/2)^2)) ≤ (1:ℝ)/2 := by
  have hs : 0 < S := by linarith
  have ht : 1 ≤ S*ε := by rwa [mul_comm,← div_le_iff₀ hs]
  have hu : 4*S ≤ scale S * (ε/2)^2 := by
    unfold scale
    have hh := mul_le_mul_of_nonneg_left (one_le_pow₀ ht (n := 2)) hs.le
    linarith only [hh]
  have hm := (log_le_iff_le_exp (by positivity)).mp hM
  have hh : (Fintype.card M : ℝ) ≤ exp S := by linarith only [hm]
  rw [Real.rpow_one,neg_mul]
  refine (mul_le_mul_of_nonneg_right hh (by positivity)).trans ?_
  rw [mul_left_comm,← exp_add,← sub_eq_add_neg,← neg_sub,exp_neg,← div_eq_mul_inv,
    div_le_div_iff₀ (exp_pos _) (by norm_num),one_mul]
  linarith only [hu,h,add_one_le_exp (scale S * (ε/2)^2 - S)]

lemma scale_cost (V : Type) [Fintype V] (h : 100 ≤ S)
    (hv : log (2 + (Fintype.card V : ℝ)) ≤ S) :
    16*(scale S)^(1:ℝ) * packedEnergy Unit ^ 2 *
      log (Fintype.card (Packed (fun _ : Unit => V)) : ℝ) ≤ S^8 := by
  have hs : 2 ≤ S := by linarith
  have h₁ := Fits.small hs (by norm_num : (0:ℝ) ≤ 16) (by linarith)
  have h₂ := Fits.small hs (by norm_num : (0:ℝ) ≤ 12) (by linarith)
  have h₃ := Fits.small hs (log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)] :
    (1:ℝ) ≤ 2 + Fintype.card V)) hv
  have he : packedEnergy Unit = 12 := by norm_num [packedEnergy]
  have hc : (Fintype.card (Packed (fun _ : Unit => V)) : ℝ) = 2 + Fintype.card V := by
    simp [Packed,Fintype.card_sigma]
  rw [Real.rpow_one,he,hc]
  exact (((h₁.mul (h₁.mul ((Fits.self hs).pow 3))).mul (h₂.pow 2)).mul h₃).bound

lemma concentrate (μ : Law X) (v : X → V → ℝ) (A : M → Mat V)
    (h : 100 ≤ S) (he : 1/S ≤ ε)
    (hv : log (2 + (Fintype.card V : ℝ)) ≤ S) (ha : log (2 + (Fintype.card M : ℝ)) ≤ S)
    (hu : ∀ x, vnorm (v x) ≤ 1) (hA : ∀ m, Small (A m)) :
    ∃ ν : Law X, Change μ ν (S^8) ∧
      ∃ r : M → ℝ, 1/2 ≤ ν.prob (fun x => ∀ m, |quad (A m) (v x) - r m| ≤ ε/2) := by
  obtain ⟨ν,hν,ht,_⟩ := regularize_exact (I := Unit) (A := fun _ => V)
    μ (fun _ => v) (fun _ x _ => (hu x).trans (by norm_num)) (scale_pos h) 1
  let r (m : M) := ν.E (fun x => quad (A m) (v x))
  refine ⟨ν,hν.mono (scale_cost V h hv),r,?_⟩
  have hs : 0 < S := by linarith
  have hp : 0 < ε := (by positivity : 0 < 1/S).trans_le he
  let g := fun m x => quad (A m) (v x) - r m
  have hu' := simultaneous ν g (ε/2)
  have hh := sum_le_sum (s := univ) fun m _ =>
    ht () (A m) (hA m) (ε/2) (by positivity)
  rw [sum_const,card_univ,nsmul_eq_mul] at hh
  have hg : (∑ m, ν.prob (fun x => ε/2 < |g m x|)) ≤ 1/2 :=
    hh.trans (tail_cost h he ha)
  change 1/2 ≤ ν.prob (fun x => ∀ m, |g m x| ≤ ε/2)
  linarith only [hu',hg]

end Packing
end LogRank.ScaleTransfer.Coord
