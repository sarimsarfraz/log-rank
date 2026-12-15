module

public import LogRank.Interaction.Tensor

/-! Turning the two numerical pairing conclusions into matrix intertwiners. -/
@[expose] public section
noncomputable section
namespace LogRank.Interaction.Tensor
open GroupEntropy Finset Module
open scoped Matrix Kronecker ComplexConjugate Classical

variable {G ι κ α β : Type} [Group G] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  (U : URep G ι) (V : URep G κ) (a : URep G α) (b : URep G β)

def amplify : (a.inter b) →ₗ[ℂ] ((U.tensor a).inter (U.tensor b)) where
  toFun S := ⟨(1 : Matrix ι ι ℂ) ⊗ₖ S.val,by
    rw [URep.mem_inter_iff]
    intro g
    change (U.mat g ⊗ₖ a.mat g) * _ = _ * (U.mat g ⊗ₖ b.mat g)
    rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul,
      (a.mem_inter_iff b _).mp S.property g]⟩
  map_add' _ _ := Subtype.ext (Matrix.kronecker_add _ _ _)
  map_smul' _ _ := Subtype.ext (Matrix.kronecker_smul _ _ _)

theorem amplify_injective [Nonempty ι] : Function.Injective (amplify U a b) := by
  intro S T he
  let k := Classical.arbitrary ι
  apply Subtype.ext
  ext i j
  have hh := congrArg (fun M => M.val (k,i) (k,j)) he
  change ((1 : Matrix ι ι ℂ) ⊗ₖ S.val) (k,i) (k,j) =
    ((1 : Matrix ι ι ℂ) ⊗ₖ T.val) (k,i) (k,j) at hh
  simpa only [Matrix.kronecker_apply,Matrix.one_apply_eq,one_mul] using hh

variable {U V a b} {J : Subgroup G} {t : ℝ} [Nonempty ι]

theorem Certifies.pure (hc : Certifies a b J t) (hu : Permitted U J t)
    {M} (hm : M ∈ (U.tensor a).inter (U.tensor b)) :
    ∃ S ∈ a.inter b, M = (1 : Matrix ι ι ℂ) ⊗ₖ S := by
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (hc.2 U hu).symm).mp (amplify_injective U a b)
  obtain ⟨S,hS⟩ := hs ⟨M,hm⟩
  exact ⟨S.val,S.property,congrArg Subtype.val hS.symm⟩

theorem Certifies.equivalent [Fintype G] [Nonempty κ] (hc : Certifies a b J t)
    (hu : Permitted U J t) (hv : Permitted V J t)
    {M} (hm : M ∈ (U.tensor a).inter (V.tensor b)) (hn : M ≠ 0) :
    (U.restrict J).Equivalent (V.restrict J) := by
  have hp : mult (U.tensor a) (V.tensor b) ≠ 0 := by
    intro h
    rw [(mult_zero_iff _ _).mp h,Submodule.mem_bot] at hm
    exact hn hm
  have he : (U.restrict J).chi = (V.restrict J).chi :=
    funext fun g => hc.1 U V hu hv hp g g.property
  obtain ⟨S,hS,hn⟩ := has_map _ _ ((same_iff hu.2 hv.2).mp he)
  exact URep.equivalent_of_inter hS hn hu.2 hv.2

end LogRank.Interaction.Tensor
