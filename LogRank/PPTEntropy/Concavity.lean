module
public import LogRank.PPTEntropy.Gram

/-! Entropy of a mixture and elementary Holevo bounds. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker
open Real

variable {X Y I J K L : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
  [Fintype K] [Fintype L]

variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]

namespace State

variable (G : State I)

omit [DecidableEq I] in
lemma diag_nonneg (i : I) : 0 ≤ (G.A i i).re :=
  (Complex.nonneg_iff.mp G.psd.diag_nonneg).1

lemma diag_in (Q : Mat I) (hq : Q * Qᴴ = 1) :
    G.H ≤ ∑ i, negMulLog ((Qᴴ * G.A * Q) i i).re := by
  let W : State I := ⟨Qᴴ * G.A * Q,G.psd.conjTranspose_mul_mul_same Q,
    by rw [trace_mul_cycle,hq,Matrix.one_mul,G.tr]⟩
  have hm : G.A * Q = Q * W.A := by
    change G.A * Q = Q * (Qᴴ * G.A * Q)
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hq,Matrix.one_mul]
  have he : G.logM * Q = Q * W.logM := G.intertwine W hm _
  have hh : G.H = W.H := by
    apply Complex.ofReal_injective
    apply neg_injective
    rw [← G.trace_log,← W.trace_log]
    change _ = (Qᴴ * G.A * Q * W.logM).trace
    rw [Matrix.mul_assoc _ Q,← he,← Matrix.mul_assoc,trace_mul_cycle,
      ← Matrix.mul_assoc,hq,Matrix.one_mul]
  exact hh.trans_le W.diag_entropy

end State

variable (μ : Law X) (ρ : X → State I)

theorem concave : μ.E (fun x => (ρ x).H) ≤ (mean μ ρ).H := by
  let M := mean μ ρ
  let q := M.basisM
  let p := fun i x => ((qᴴ * (ρ x).A * q) i i).re
  have he (i : I) : ∑ x, μ x * p i x = M.eig i := by
    have h := congrArg (fun T : Mat I => (T i i).re) M.basis_diag
    change ((qᴴ * (∑ x, μ x • (ρ x).A) * q) i i).re =
      (diagonal (fun j => (M.eig j:ℂ)) i i).re at h
    simpa only [Matrix.mul_sum,Matrix.mul_smul,Matrix.sum_mul,Matrix.smul_mul,
      Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,Complex.re_sum,
      Complex.re_ofReal_mul,diagonal_apply_eq,Complex.ofReal_re] using! h
  have hn (i : I) (x : X) : 0 ≤ p i x :=
    (Complex.nonneg_iff.mp ((ρ x).psd.conjTranspose_mul_mul_same q).diag_nonneg).1
  calc
    _ ≤ μ.E (fun x => ∑ i, negMulLog (p i x)) :=
      μ.E_mono fun x _ => (ρ x).diag_in q M.right
    _ = ∑ i, ∑ x, μ x * negMulLog (p i x) := by
      simp only [Law.E,Finset.mul_sum]
      rw [sum_comm]
    _ ≤ _ := by
      change _ ≤ M.H
      rw [M.entropy]
      refine sum_le_sum fun i _ => ?_
      exact (average_entropy μ (p i) μ.nn μ.total (hn i)).trans_eq
        (congrArg negMulLog (he i))

lemma holevo_nn : 0 ≤ holevo μ ρ := sub_nonneg.mpr (concave μ ρ)

lemma holevo_le : holevo μ ρ ≤ log (Fintype.card I : ℝ) :=
  (sub_le_self _ (sum_nonneg fun x _ => mul_nonneg (μ.nn x) (ρ x).H_nn)).trans
    (mean μ ρ).H_le

end LogRank.PPT
