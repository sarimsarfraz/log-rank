module
public import LogRank.SimpleDegree.DilationCentral
public import LogRank.SimpleDegree.Suzuki
public import LogRank.SimpleDegree.Ree

/-! Separation witnesses from explicit matrices in the Suzuki and small Ree groups. -/
@[expose] public section
noncomputable section
namespace LogRank.SimpleDegree
open Finset
open scoped Classical Pointwise

open GroupEntropy Subgroup Real
open scoped Classical Matrix ComplexConjugate

variable {F S : Type} [Field F] [Finite F] [Group S]


section SuzukiGroups

variable [CharP F 2]

theorem suzuki_central_separation [Nontrivial S]
    (m : ℕ) (hq : Nat.card F = 2^(2*m+1))
    (p : suzukiGroup F m →* S) (hp : Function.Surjective p)
    (hk : p.ker ≤ center (suzukiGroup F m)) :
    ManySeparated S := by
  let θ := iterateFrobenius F 2 (m+1)
  have ht := Suzuki.twist_sq m hq
  exact matrix_separation (by simp) (suzukiGroup F m)
    (Suzuki.U θ 0) (Suzuki.U_mem θ 0) (Suzuki.root_add θ) (Suzuki.root_injective θ)
    (Suzuki.factor θ) (Suzuki.factor_injective θ ht)
    (Suzuki.D θ) (Suzuki.D_mem θ) (Suzuki.move θ ht) p hp hk

theorem suzuki_separation (m : ℕ) (hq : Nat.card F = 2^(2*m+1)) :
    ManySeparated (suzukiGroup F m) := by
  let θ := iterateFrobenius F 2 (m+1)
  let f (x : F) : suzukiGroup F m := ⟨Suzuki.U θ 0 x,Suzuki.U_mem θ 0 x⟩
  have : Nontrivial (suzukiGroup F m) := ⟨f 0,f 1, fun he =>
    zero_ne_one (Suzuki.root_injective θ (congrArg Subtype.val he))⟩
  exact suzuki_central_separation m hq (MonoidHom.id _) Function.surjective_id (by simp)

end SuzukiGroups

section ReeGroups

variable [CharP F 3]

theorem small_ree_central_separation [Nontrivial S] (m : ℕ)
    (p : smallReeGroup F m →* S) (hp : Function.Surjective p)
    (hk : p.ker ≤ center (smallReeGroup F m)) :
    ManySeparated S := by
  let θ := iterateFrobenius F 3 m
  exact matrix_separation (by simp) (smallReeGroup F m) (Ree.gamma θ)
    (Ree.gamma_mem θ) (Ree.root_add θ) (Ree.root_injective θ)
    (fun c : Fˣ => (c:F)⁻¹) Ree.factor_injective
    (Ree.diagonalGenerator θ) (Ree.diagonal_mem θ) (Ree.move θ) p hp hk

theorem small_ree_separation (m : ℕ) :
    ManySeparated (smallReeGroup F m) := by
  let θ := iterateFrobenius F 3 m
  let f (x : F) : smallReeGroup F m := ⟨Ree.gamma θ x,Ree.gamma_mem θ x⟩
  have : Nontrivial (smallReeGroup F m) := ⟨f 0,f 1, fun he =>
    zero_ne_one (Ree.root_injective θ (congrArg Subtype.val he))⟩
  exact small_ree_central_separation m (MonoidHom.id _) Function.surjective_id (by simp)

end ReeGroups

end LogRank.SimpleDegree
