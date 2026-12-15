module
public import LogRank.PPTBi.Average
public import LogRank.PPTView.Prefix

/-! Grow the number of sites by at least a factor of three halves. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Bi
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker
open Mirror Real

variable {A B C D I J K X S R : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype J] [Fintype K] [Fintype X] [Fintype S] [Fintype R]

open Site

variable {k : ℕ} {G : State (A × (Fin k → Flags.Site B))}

theorem step (i : Fin k) (hs : Symmetric G) :
    ∃ (k' : ℕ) (j : Fin k') (H : State (A × (Fin k' → Flags.Site B))),
      3*k ≤ 2*k' ∧ Symmetric H ∧
      Close (output G i) (output H j) (2 * √(log (Fintype.card A:ℝ)/k)) := by
  obtain ⟨l,e,hl,hpos,h⟩ := Mirror.select (Nat.zero_le _ |>.trans_lt i.isLt) hs
  have : Nonempty (Fin l) := ⟨⟨0,hpos⟩⟩
  let j : Fin (l+l) := ⟨0,by omega⟩
  let f : Fin (l+l) ↪ (Fin l ⊕ Fin l) :=
    (Fintype.equivOfCardEq (by simp : Fintype.card (Fin (l+l)) =
      Fintype.card (Fin l ⊕ Fin l))).toEmbedding
  let H := marginal G e
  obtain ⟨P,hP⟩ := reflection H
  let Q := symmetrize (double (Flags.flip B) P)
  refine ⟨l+l,j,marginal Q f,by omega,(symmetric _).marginal f,?_⟩
  let v := log (Fintype.card A:ℝ)/k
  have he (u : Fin l) :
      √(2 * conditional H (atSite A (Flags.Site B) u)) ≤ 4 * √v := by
    have hp : (0:ℝ) ≤ log (Fintype.card A:ℝ) :=
      log_nonneg (by exact_mod_cast Fintype.card_pos_iff.mpr G.leftMarg.nonempty)
    have hv : 0 ≤ v := div_nonneg hp (by positivity)
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,sq_sqrt hv]
    unfold v H
    apply (mul_le_mul_of_nonneg_left (h u) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    ring
  let u : Fin l := ⟨0,hpos⟩
  have hh := doubled (hs.marginal e) hP he u (f j)
  rw [output_marginal,symm_eq hs _ i,show 4*√v/2 = 2*√v by ring] at hh
  rw [output_marginal]
  exact hh

end LogRank.PPT.Bi
