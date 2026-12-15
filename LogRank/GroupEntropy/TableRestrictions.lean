module

public import LogRank.GroupEntropy.Equivalent

/-!
# Restricting a table to intersections of kernels

The no-fold hypothesis is a finite mass condition on good representatives
for every subgroup of suitably small log index. We use it only for
intersections of at most K kernels of supported labels.
-/

@[expose] public section
noncomputable section

namespace LogRank.GroupEntropy.Table

open Entropy Entropy.Law Finset Real
open scoped Matrix ComplexConjugate Classical

variable {G A : Type} [Group G] [Fintype G] [Fintype A] (P : Table G A)

/-- Intersection of the kernels of labels in B. -/
def common (B : Finset A) : Subgroup G where
  carrier := {g | ∀ a ∈ B, g ∈ (P.rep a).ker}
  one_mem' _ _ := Subgroup.one_mem _
  mul_mem' hg hh a ha := Subgroup.mul_mem _ (hg a ha) (hh a ha)
  inv_mem' hg a ha := Subgroup.inv_mem _ (hg a ha)

theorem mem_common (B : Finset A) (g : G) :
    g ∈ P.common B ↔ ∀ a ∈ B, g ∈ (P.rep a).ker := Iff.rfl

@[simp] theorem common_empty : P.common ∅ = ⊤ := by
  ext g
  simp [mem_common]

theorem common_insert (a : A) (B : Finset A) :
    P.common (insert a B) = (P.rep a).ker ⊓ P.common B := by
  ext g
  simp [mem_common]

theorem common_anti : Antitone P.common := by
  intro B D h g hg
  exact fun a ha => hg a (h ha)

def tag (B : Finset A) (a : A) (g : G) : ℂ :=
  if g ∈ P.common B then P.chi a g else 0

theorem tag_eq (B : Finset A) (a b : A) :
    P.tag B a = P.tag B b ↔ ∀ g ∈ P.common B, P.chi a g = P.chi b g := by
  constructor
  · intro h g hg
    simpa only [tag,ite_eq_left hg] using congrFun h g
  intro h
  funext g
  unfold tag
  split
  next hg => exact h g hg
  rfl

theorem full_triv (H : Subgroup G) : (P.rep P.triv).Full H := by
  intro g
  refine ⟨1,H.one_mem,?_⟩
  rw [map_one]
  apply Eq.symm
  apply ((P.rep P.triv).chi_id_iff g).mp
  exact (P.chi_triv g).trans (P.chi_triv 1).symm

def restrictions : letI := P.fusion; Restrictions A (G → ℂ) :=
  letI := P.fusion
  { tag := P.tag
    good := fun B a => (P.rep a).Full (P.common B)
    coarsen := fun {B D} h {a b} he => (P.tag_eq D a b).mpr
      (fun g hg => (P.tag_eq B a b).mp he g (P.common_anti h hg))
    trivial := fun B => P.full_triv (P.common B)
    extend := by
      intro B x a z hx ha hz
      exact P.full_extend (P.common_anti (subset_insert _ _))
        (by rw [P.common_insert]; exact inf_le_left) hx ha hz
    recover := by
      intro B x y a b z ha hb hxz hyz
      let D := insert x (insert y B)
      have hD : P.common D ≤ P.common B :=
        P.common_anti (subset_trans (subset_insert _ _) (subset_insert _ _))
      have hx : P.common D ≤ (P.rep x).ker := by rw [common_insert]; exact inf_le_left
      have hy : P.common D ≤ (P.rep y).ker := by
        rw [common_insert,common_insert]
        exact inf_le_right.trans inf_le_left
      obtain ⟨h₁,h₂⟩ := P.full_recover hD hx hy ha hb hxz hyz
      exact ⟨(P.tag_eq D a b).mpr h₁,fun h =>
        (P.tag_eq B x y).mpr (h₂ ((P.tag_eq B a b).mp h))⟩ }

/-- Base-two logarithm of a finite cardinality. -/
def bits (n : ℕ) : ℝ := log (n:ℝ) / log 2

/-- Number of distinct matrices in the image. -/
def imageSize (a : A) : ℕ := Nat.card (Set.range (P.rep a).mat)

theorem imageSize_eq (a : A) : P.imageSize a = (P.rep a).ker.index := (P.rep a).index_ker.symm

theorem bits_index_inf (H D : Subgroup G) :
    bits (H ⊓ D).index ≤ bits H.index + bits D.index := by
  have hH : 0 < (H.index : ℝ) := by exact_mod_cast H.index_pos
  have hD : 0 < (D.index : ℝ) := by exact_mod_cast D.index_pos
  have hHD : 0 < ((H ⊓ D).index : ℝ) := by exact_mod_cast (H ⊓ D).index_pos
  have he := log_le_log hHD (Nat.cast_le.mpr Subgroup.index_inf_le)
  rw [Nat.cast_mul,log_mul hH.ne' hD.ne'] at he
  unfold bits
  rw [← add_div]
  exact div_le_div_of_nonneg_right he (log_nonneg (by norm_num))

theorem common_bits (B : Finset A) :
    bits (P.common B).index ≤ ∑ a ∈ B, bits (P.imageSize a) := by
  induction B using Finset.induction_on with
  | empty => simp [bits]
  | @insert a B h ih =>
    rw [P.common_insert,sum_insert h,P.imageSize_eq]
    exact (bits_index_inf _ _).trans (add_le_add_right ih _)

def SmallImages (S : Finset A) (B : ℝ) : Prop :=
  ∀ a ∈ S, bits (P.imageSize a) ≤ B

/-- All labels in F retain full image and no two are equivalent on H. -/
def Representatives (H : Subgroup G) (S F : Finset A) : Prop :=
  F ⊆ S ∧ (∀ a ∈ F, (P.rep a).Full H) ∧
    ∀ a ∈ F, ∀ b ∈ F, ((P.rep a).restrict H).Equivalent ((P.rep b).restrict H) → a = b

/-- At each admissible subgroup, one can discard weight at most 1/K
and retain pairwise inequivalent good restrictions. Keeping the heaviest
member per good class minimizes the discarded weight. -/
def NoFold (μ : A → ℝ) (S : Finset A) (K B : ℝ) : Prop :=
  ∀ H : Subgroup G, bits H.index ≤ K*B →
    ∃ F, P.Representatives H S F ∧ (∑ a ∈ S \ F, μ a) ≤ K⁻¹

theorem restrict_nofold {μ : A → ℝ} {S : Finset A} {K B : ℝ} (hB : 0 ≤ B)
    (hi : P.SmallImages S B) (hnf : P.NoFold μ S K B) :
    letI := P.fusion
    P.restrictions.NoFold μ S K K⁻¹ := by
  intro D hD hd
  have hindex : bits (P.common D).index ≤ K*B := by
    calc
      _ ≤ ∑ a ∈ D, bits (P.imageSize a) := P.common_bits D
      _ ≤ ∑ _ ∈ D, B := sum_le_sum fun a ha => hi a (hD ha)
      _ = (D.card : ℝ) * B := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hd hB
  obtain ⟨F,⟨hF,hg,he⟩,hm⟩ := hnf _ hindex
  refine ⟨F,hF,hg,?_,hm⟩
  intro a ha b hb h
  exact he a ha b hb ((P.full_equivalent (hg a ha) (hg b hb)).mpr ((P.tag_eq D a b).mp h))

end LogRank.GroupEntropy.Table
