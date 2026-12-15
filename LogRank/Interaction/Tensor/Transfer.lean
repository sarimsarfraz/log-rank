module

public import LogRank.Interaction.Tensor.Certificate

/-!
# Combining a local test with a recursive test

One intersection suffices. All test data are fixed before either
noise representation is quantified. The trivial noise factor
transports the dimension of the original intertwiner space.
-/
@[expose] public section
noncomputable section
namespace LogRank.Interaction.Tensor
open GroupEntropy Finset Module
open scoped Matrix Kronecker ComplexConjugate Classical

variable {G ι κ α β : Type} [Group G] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  (U : URep G ι) (V : URep G κ) (a : URep G α) (b : URep G β)

variable {a b U V} {J M : Subgroup G} {m : ℝ}

theorem Permitted.restrict {K : Subgroup J} (h : Permitted U M m)
    (hM : M ≤ K.map J.subtype) : Permitted (U.restrict J) K m := by
  refine ⟨h.1,?_⟩
  intro D hD
  have hh := (h.up hM).2
  rw [URep.mem_inter_iff] at hD
  apply hh D
  rw [URep.mem_inter_iff]
  rintro ⟨g,hg⟩
  obtain ⟨t,ht,rfl⟩ := hg
  exact hD ⟨t,ht⟩

theorem trivial_permitted (M : Subgroup G) (hm : 0 ≤ m) :
    Permitted (URep.trivial G) M m := by
  constructor
  · simpa using Real.one_le_exp hm
  intro D _
  refine ⟨D 0 0,?_⟩
  ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  simp [hi,hj]

variable [Fintype G]

theorem trivial_mult (a : URep G α) (b : URep G β) :
    mult ((URep.trivial G).tensor a) ((URep.trivial G).tensor b) = mult a b :=
  mult_congr (by funext g; simp) (by funext g; simp)

theorem excluded (hm : 0 ≤ m)
    (h : ∀ {i j : Type} [Fintype i] [DecidableEq i] [Nonempty i]
      [Fintype j] [DecidableEq j] [Nonempty j] (W : URep G i) (Z : URep G j),
      Permitted W M m → Permitted Z M m → mult (W.tensor a) (Z.tensor b) = 0) :
    Certifies a b M m := by
  refine ⟨fun W Z hw hz hn => (hn (h W Z hw hz)).elim,?_⟩
  intro i _ _ _ W hw
  rw [h W W hw hw,← trivial_mult a b]
  exact (h _ _ (trivial_permitted M hm) (trivial_permitted M hm)).symm

variable {δ ε : Type} [Fintype δ] [DecidableEq δ] [Fintype ε] [DecidableEq ε]
    {c : URep J δ} {d : URep J ε}

def Transfers (a : URep G α) (b : URep G β) (M : Subgroup G) (m : ℝ)
    (c : URep J δ) (d : URep J ε) : Prop :=
  ∀ {i j : Type} [Fintype i] [DecidableEq i] [Nonempty i]
    [Fintype j] [DecidableEq j] [Nonempty j] (W : URep G i) (Z : URep G j),
    Permitted W M m → Permitted Z M m → mult (W.tensor a) (Z.tensor b) =
      mult ((W.restrict J).tensor c) ((Z.restrict J).tensor d)

theorem Transfers.base (ht : Transfers a b M m c d) (hm : 0 ≤ m) : mult a b = mult c d := by
  rw [← trivial_mult a b,ht _ _ (trivial_permitted M hm) (trivial_permitted M hm)]
  exact trivial_mult c d

theorem Transfers.lift (ht : Transfers a b M m c d) (hm : 0 ≤ m)
    {K : Subgroup J} (hc : Certifies c d K m) : Certifies a b (M ⊓ K.map J.subtype) m := by
  constructor
  · intro i j _ _ _ _ _ _ W Z hw hz hn g hg
    rw [ht W Z (hw.up inf_le_left) (hz.up inf_le_left)] at hn
    obtain ⟨t,hk,rfl⟩ := (Subgroup.mem_inf.mp hg).2
    exact hc.1 _ _ (hw.restrict inf_le_right) (hz.restrict inf_le_right) hn t hk
  · intro i _ _ _ W hw
    rw [ht _ _ (hw.up inf_le_left) (hw.up inf_le_left),ht.base hm]
    exact hc.2 _ (hw.restrict inf_le_right)

end LogRank.Interaction.Tensor
