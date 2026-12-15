module
public import LogRank.SimpleDegree.MatrixDifference
public import LogRank.SimpleDegree.Suzuki
public import LogRank.SimpleDegree.Ree

/-! Single-class difference sets for all central images of the twisted rank-one matrix groups. -/
@[expose] public section
noncomputable section
namespace LogRank.SimpleDegree
open Finset
open scoped Classical Pointwise

open GroupEntropy Subgroup Real
open scoped Classical Matrix ComplexConjugate

variable {F S : Type} [Field F] [Finite F] [Group S]


open Matrix Twisted

section SuzukiGroups

omit [Finite F] in
lemma Suzuki.reverse (θ : F →+* F) :
    reversal 4 (1:F) (by simp) * Suzuki.U θ 0 1 ≠
      Suzuki.U θ 0 1 * reversal 4 (1:F) (by simp) := by
  intro he
  have h := congrArg (fun A : GeneralLinearGroup (Fin 4) F => (A : Matrix (Fin 4) (Fin 4) F) 0 0) he
  simp [Suzuki.U,lower,reversal,Matrix.mul_apply,
    Fin.sum_univ_four, Fin.rev] at h

variable [CharP F 2]

theorem suzuki_central_differences (m : ℕ) (hq : Nat.card F = 2^(2*m+1))
    (p : suzukiGroup F m →* S) (hp : Function.Surjective p)
    (hk : p.ker ≤ center (suzukiGroup F m)) :
    FewDifferences S := by
  let θ := iterateFrobenius F 2 (m+1)
  have ht := Suzuki.twist_sq m hq
  exact matrix_differences (by simp) (suzukiGroup F m)
    (Suzuki.U θ 0) (Suzuki.U_mem θ 0) (Suzuki.root_add θ)
    (Suzuki.factor θ) (Suzuki.factor_injective θ ht)
    (Suzuki.D θ) (Suzuki.D_mem θ) (Suzuki.move θ ht)
    _ (Subgroup.subset_closure (Or.inr rfl)) (Suzuki.reverse θ) p hp hk

theorem suzuki_differences (m : ℕ) (hq : Nat.card F = 2^(2*m+1)) :
    FewDifferences (suzukiGroup F m) := by
  exact suzuki_central_differences m hq (MonoidHom.id _) Function.surjective_id (by simp)

end SuzukiGroups

section ReeGroups

omit [Finite F] in
lemma Ree.reverse (θ : F →+* F) :
    reversal 7 (-1:F) (by simp) * Ree.gamma θ 1 ≠
      Ree.gamma θ 1 * reversal 7 (-1:F) (by simp) := by
  intro he
  have h := congrArg (fun A : GeneralLinearGroup (Fin 7) F => (A : Matrix (Fin 7) (Fin 7) F) 0 0) he
  simp [Ree.gamma,upper,reversal,Matrix.mul_apply,
    Fin.sum_univ_seven,Fin.rev] at h

variable [CharP F 3]

theorem small_ree_central_differences (m : ℕ)
    (p : smallReeGroup F m →* S) (hp : Function.Surjective p)
    (hk : p.ker ≤ center (smallReeGroup F m)) :
    FewDifferences S := by
  let θ := iterateFrobenius F 3 m
  exact matrix_differences (by simp) (smallReeGroup F m)
    (Ree.gamma θ) (Ree.gamma_mem θ) (Ree.root_add θ)
    (fun c : Fˣ => (c:F)⁻¹) Ree.factor_injective
    (Ree.diagonalGenerator θ) (Ree.diagonal_mem θ) (Ree.move θ)
    _ (Subgroup.subset_closure (Or.inr rfl)) (Ree.reverse θ) p hp hk

theorem small_ree_differences (m : ℕ) :
    FewDifferences (smallReeGroup F m) := by
  exact small_ree_central_differences m (MonoidHom.id _) Function.surjective_id (by simp)

end ReeGroups

end LogRank.SimpleDegree
