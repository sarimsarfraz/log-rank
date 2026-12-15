module

public import LogRank.Interaction.Tensor.Certificate

/-!
# Cancellation across a restriction

Equality of restricted noise characters alone does not imply global
equality. If the product with a common fixed factor is irreducible
on the subgroup, a restricted intertwiner tensored with the identity
already intertwines the original products. Cancelling an invertible
matrix gives the required global intertwiner.
-/
@[expose] public section
noncomputable section
namespace LogRank.Interaction.Tensor
open GroupEntropy Finset Module
open scoped Matrix Kronecker ComplexConjugate Classical

variable {G ι κ α β : Type} [Group G] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  (U : URep G ι) (V : URep G κ) (a : URep G α) (b : URep G β)

variable {U V a} {J : Subgroup G}

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [DecidableEq α] in
lemma kronecker_cancel {B C : Matrix ι κ ℂ} {D : Matrix α α ℂ}
    (hd : D ≠ 0) (h : B ⊗ₖ D = C ⊗ₖ D) : B = C := by
  obtain ⟨i,j,he⟩ : ∃ i j, D i j ≠ 0 := by
    by_contra! hh
    exact hd (Matrix.ext fun i j => hh i j)
  ext s t
  exact mul_right_cancel₀ he (congrArg (fun E => E (s,i) (t,j)) h)

lemma tensor_inter (D : Matrix ι κ ℂ) (g : G) (ha : Nonempty α) :
    (U.tensor a).mat g * (D ⊗ₖ (1 : Matrix α α ℂ)) =
        (D ⊗ₖ (1 : Matrix α α ℂ)) * (V.tensor a).mat g ↔
      U.mat g * D = D * V.mat g := by
  have hn : a.mat g ≠ 0 := by
    intro h
    have hh : a.mat g * a.mat g⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
    rw [h,Matrix.zero_mul] at hh
    exact zero_ne_one hh
  change (U.mat g ⊗ₖ a.mat g) * _ = _ * (V.mat g ⊗ₖ a.mat g) ↔ _
  rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
  exact ⟨kronecker_cancel hn,fun h => by rw [h]⟩

variable [Fintype G] [Nonempty ι]

theorem inter_global (h : U.chi = V.chi) (hu : (U.restrict J).Scalar) :
    (U.restrict J).inter (V.restrict J) = U.inter V := by
  have he : (U.restrict J).chi = (V.restrict J).chi := by
    funext g
    rw [URep.restrict_chi,URep.restrict_chi,h]
  have hu' : U.Scalar := by
    intro M hM
    rw [URep.mem_inter_iff] at hM
    exact hu M fun g => hM g
  symm
  refine Submodule.eq_of_le_of_finrank_eq ?_
    ((one_of_same hu' h).trans (one_of_same hu he).symm)
  intro M hm
  rw [URep.mem_inter_iff] at hm ⊢
  exact fun g => hm g

theorem global_cancel [Nonempty α]
    (hu : U.Scalar) (hv : V.Scalar)
    (hu' : (U.restrict J).Scalar) (ht : ((U.tensor a).restrict J).Scalar)
    (he : (U.tensor a).chi = (V.tensor a).chi)
    (hj : (U.restrict J).chi = (V.restrict J).chi) :
    U.chi = V.chi := by
  obtain ⟨D,hD,hn⟩ := has_map (U.restrict J) (V.restrict J)
    (by rw [one_of_same hu' hj]; exact one_ne_zero)
  have h : (D ⊗ₖ (1 : Matrix α α ℂ)) ∈ (U.tensor a).inter (V.tensor a) := by
    rw [← inter_global he ht,URep.mem_inter_iff]
    rw [URep.mem_inter_iff] at hD
    exact fun g => (tensor_inter D (g:G) ‹Nonempty α›).mpr (hD g)
  rw [URep.mem_inter_iff] at h
  refine hu.chi_eq hv ?_ hn
  rw [URep.mem_inter_iff]
  exact fun g => (tensor_inter D g ‹Nonempty α›).mp (h g)

end LogRank.Interaction.Tensor
