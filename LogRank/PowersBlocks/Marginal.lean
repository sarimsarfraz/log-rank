module
public import LogRank.PowersBlocks.Compression
public import LogRank.PowersEntropy.DPI.Partial

/-!
# Constraining each compressed spectrum by its partial trace

A normalized eigenvector has unit mass across its rows. Testing
the partial trace against each row bounds the eigenvalue times
that row's mass. This works for arbitrary positive matrices.
-/
@[expose] public section
noncomputable section
namespace LogRank.PowersBlocks
open PowersEntropy Entropy Matrix Finset Real
open scoped Classical Matrix

variable {X ι κ α β : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
  [DecidableEq ι] [DecidableEq κ] {R m n N : ℕ} {K U d : ℝ}

lemma Spectrum.q_lower (s : Spectrum κ) (k : κ) (x : κ → ℝ) :
    s.v k * (s.U.col k ⬝ᵥ x)^2 ≤ quad s.mat x := by
  rw [Spectrum.mat,s.qrot]
  exact single_le_sum (fun j _ => mul_nonneg (s.nn j) (sq_nonneg ((s.Uᵀ *ᵥ x) j))) (mem_univ k)

omit [DecidableEq κ] in
lemma dot_embed (x : ι × κ → ℝ) (i : ι) (y : κ → ℝ) :
    x ⬝ᵥ embedVec i y = (fun k => x (i,k)) ⬝ᵥ y := by
  simp [dotProduct,embedVec,Fintype.sum_prod_type,mul_ite]

lemma Spectrum.v_le (s : Spectrum (ι × κ)) {u : ℝ} (hu : 0 ≤ u)
    (h : ∀ y : κ → ℝ, quad (ptr s.mat) y ≤ u * (y ⬝ᵥ y)) (k : ι × κ) :
    s.v k ≤ Fintype.card ι * u := by
  let x := s.U.col k
  let z (i : ι) (j : κ) := x (i,j)
  have hnorm : ∑ i, z i ⬝ᵥ z i = 1 := by
    have hh := s.unit k
    rw [dotProduct,Fintype.sum_prod_type] at hh
    exact hh
  have hr (i) : s.v k * (z i ⬝ᵥ z i) ≤ u := by
    have hv := h (z i)
    rw [quad_ptr] at hv
    have he : s.v k * (z i ⬝ᵥ z i)^2 ≤ u * (z i ⬝ᵥ z i) := by
      have ha := s.q_lower k (embedVec i (z i))
      rw [dot_embed] at ha
      have hp (v) : 0 ≤ quad s.mat v :=
        (mul_nonneg (s.nn k) (sq_nonneg _)).trans (s.q_lower k v)
      exact ha.trans ((single_le_sum (fun j _ => hp (embedVec j (z i))) (mem_univ i)).trans hv)
    by_cases hz : z i ⬝ᵥ z i = 0
    · rwa [hz,mul_zero]
    have hpos : 0 < z i ⬝ᵥ z i :=
      lt_of_le_of_ne (sum_nonneg fun _ _ => mul_self_nonneg _) (Ne.symm hz)
    rw [sq,← mul_assoc] at he
    exact le_of_mul_le_mul_right he hpos
  have hb := sum_le_sum (s := univ) fun i _ => hr i
  rwa [← Finset.mul_sum,hnorm,mul_one,sum_const,card_univ,nsmul_eq_mul] at hb

end LogRank.PowersBlocks
