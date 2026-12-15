module

public import LogRank.Interaction.Tensor.Pure

/-!
# Fixed tensor factors in finite solvable groups

The representations are complex unitary matrices. 'Scalar' means
that the commutant consists of the scalar matrices. Intertwiners
in 'U.inter V' map from V to U. All logarithms are natural.
-/

@[expose] public section
noncomputable section
namespace LogRank.Interaction.Tensor
open GroupEntropy Finset Module
open scoped Matrix Kronecker ComplexConjugate Classical

variable {G ι κ α β : Type} [Group G] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  (U : URep G ι) (V : URep G κ) (a : URep G α) (b : URep G β)
open Real

def testScale (u v R : ℕ) : ℝ := 1 + log u + log R + 3*log v

def FixedFactors : Prop :=
  ∀ (Q i j : Type) [Group Q] [Fintype Q] [Group.IsSolvable Q]
    [Fintype i] [DecidableEq i] [Nonempty i] [Fintype j] [DecidableEq j] [Nonempty j]
    (X : URep Q i) (Y : URep Q j) (v R : ℕ),
    X.Scalar → Y.Scalar → 1 ≤ R → OrderBound X R → OrderBound Y R →
    ∃ J : Subgroup Q, J.IsSubnormal ∧
      log J.index ≤ 10^50 * testScale (Fintype.card i + Fintype.card j) v R ^ 24 ∧
      (∀ (p q : Type) [Fintype p] [DecidableEq p] [Nonempty p]
        [Fintype q] [DecidableEq q] [Nonempty q] (W : URep Q p) (Z : URep Q q),
        Fintype.card p ≤ v → Fintype.card q ≤ v →
        (W.restrict J).Scalar → (Z.restrict J).Scalar →
        ∀ T ∈ (W.tensor X).inter (Z.tensor Y), T ≠ 0 →
          (W.restrict J).Equivalent (Z.restrict J)) ∧
      (∀ (p : Type) [Fintype p] [DecidableEq p] [Nonempty p] (W : URep Q p),
        Fintype.card p ≤ v → (W.restrict J).Scalar →
        ∀ T ∈ (W.tensor X).inter (W.tensor Y),
          ∃ S ∈ X.inter Y, T = (1 : Matrix p p ℂ) ⊗ₖ S)

theorem permitted_of_degree [Nonempty ι] {u v R : ℕ} {J : Subgroup G}
    (hd : Fintype.card ι ≤ v) (h : (U.restrict J).Scalar) :
    Permitted U J (testScale u v R) := by
  refine ⟨(log_le_iff_le_exp (by positivity)).mp ?_,h⟩
  rw [log_pow,testScale]
  push_cast
  linarith only [log_natCast_nonneg u,log_natCast_nonneg R,Solvable.log_mono_nat Fintype.card_pos hd]

theorem fixed_factors : FixedFactors := by
  intro Q i j _ _ _ _ _ _ _ _ _ X Y v R hx hy hR h₁ h₂
  let u := Fintype.card i + Fintype.card j
  have hl : 1 ≤ testScale u v R ∧ log u ≤ testScale u v R ∧ log R ≤ testScale u v R := by
    unfold testScale
    refine ⟨?_,?_,?_⟩ <;>
      linarith only [log_natCast_nonneg v,log_natCast_nonneg R,log_natCast_nonneg u]
  obtain ⟨J,hs,hc,ht⟩ := fixed_subnormal X Y hl.1 hR hl.2.2 hl.2.1 hx hy h₁ h₂
  refine ⟨J,hs,hc,?_,?_⟩
  · intro p q _ _ _ _ _ _ W Z hw hz hW hZ T hT hn
    exact ht.equivalent (permitted_of_degree W hw hW) (permitted_of_degree Z hz hZ) hT hn
  intro p _ _ _ W hw hW T hT
  exact ht.pure (permitted_of_degree W hw hW) hT

end LogRank.Interaction.Tensor
