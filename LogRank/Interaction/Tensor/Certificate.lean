module

public import LogRank.Interaction.Tensor.Cosets

/-!
# Fixed-factor tests

On passing a test, a common constituent of two products forces
agreement of the noise characters on the test subgroup. For a common
noise factor the test preserves the entire intertwiner dimension.
-/
@[expose] public section
noncomputable section
namespace LogRank.Interaction.Tensor
open GroupEntropy Finset Module
open scoped Matrix Kronecker ComplexConjugate Classical

variable {G ι κ α β : Type} [Group G] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  (U : URep G ι) (V : URep G κ) (a : URep G α) (b : URep G β)

def Permitted (J : Subgroup G) (m : ℝ) : Prop :=
  (Fintype.card ι : ℝ)^3 ≤ Real.exp m ∧ (U.restrict J).Scalar

def Certifies (J : Subgroup G) (m : ℝ) : Prop :=
  (∀ {i j : Type} [Fintype i] [DecidableEq i] [Nonempty i]
      [Fintype j] [DecidableEq j] [Nonempty j] (W : URep G i) (Z : URep G j),
      Permitted W J m → Permitted Z J m → mult (W.tensor a) (Z.tensor b) ≠ 0 →
        ∀ g ∈ J, W.chi g = Z.chi g) ∧
  (∀ {i : Type} [Fintype i] [DecidableEq i] [Nonempty i] (W : URep G i),
      Permitted W J m → mult (W.tensor a) (W.tensor b) = mult a b)

variable {a b U V} {J L : Subgroup G} {m : ℝ}

theorem Permitted.up (h : Permitted U J m) (hL : J ≤ L) : Permitted U L m :=
  ⟨h.1,scalar_mono h.2 hL⟩

theorem Permitted.scalar (h : Permitted U J m) : U.Scalar := by
  intro M hM
  rw [URep.mem_inter_iff] at hM
  exact h.2 M fun g => hM g

theorem Certifies.down (hc : Certifies a b J m) (hL : L ≤ J) : Certifies a b L m :=
  ⟨fun W Z hw hz h g hg => hc.1 W Z (hw.up hL) (hz.up hL) h g (hL hg),
    fun W hw => hc.2 W (hw.up hL)⟩

theorem Certifies.tensor_scalar [Nonempty ι] [Nonempty α] (hc : Certifies a a J m)
    (ha : a.Scalar) (h : Permitted U J m) : (U.tensor a).Scalar :=
  scalar_of_one _ ((hc.2 U h).trans ha.inter_self)

variable [Fintype G]

theorem Certifies.cancel [Nonempty ι] (hc : Certifies a b J m)
    (ha : a.Scalar) (hb : b.Scalar) (h : Permitted U J m)
    (he : U.chi = V.chi) (hm : mult (U.tensor a) (V.tensor b) ≠ 0) : a.chi = b.chi := by
  have he' : (V.tensor b).chi = (U.tensor b).chi := by
    funext g
    rw [URep.chi_tensor,URep.chi_tensor,he]
  rw [mult_congr (rfl : (U.tensor a).chi = (U.tensor a).chi) he',hc.2 U h] at hm
  exact same_of_nonzero ha hb hm

theorem kernel_test (ha : J ≤ a.ker) (hb : J ≤ b.ker) : Certifies a b J m := by
  constructor
  · intro i j _ _ _ _ _ _ W Z hw hz h g hg
    have hs : mult (W.restrict J) (Z.restrict J) ≠ 0 := by
      intro he
      have hl : (W.restrict J).inter (Z.restrict J) ≤ W.inter Z :=
        ((mult_zero_iff _ _).mp he).le.trans bot_le
      exact h ((mult_cosets W Z a b J ha hb hl).trans (by rw [he,zero_mul]))
    exact congrFun (same_of_nonzero hw.2 hz.2 hs) ⟨g,hg⟩
  · intro i _ _ _ W hw
    have hl : (W.restrict J).inter (W.restrict J) ≤ W.inter W := by
      intro M hM
      obtain ⟨c,rfl⟩ := hw.2 M hM
      rw [URep.mem_inter_iff]
      simp
    rw [mult_cosets W W a b J ha hb hl,show mult (W.restrict J) (W.restrict J) = 1
      from hw.2.inter_self,one_mul]

end LogRank.Interaction.Tensor
