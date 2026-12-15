module

public import LogRank.Central.Halves

/-!
# Subpower bounds when the central quotient has odd order

The proof reduces directly to the abelian theorem. It also applies to
products of a bounded number of subgroups with this property and to
unrelated covers on the two sides of a communication problem.
-/
@[expose] public section
noncomputable section
open scoped Classical commutatorElement
namespace LogRank

lemma GroupSubpower.of_imp {P Q : GroupProperty} (hP : GroupSubpower P)
    (h : ∀ (G : Type) [Group G] [Fintype G], Q G → P G) : GroupSubpower Q := by
  intro ε hε
  obtain ⟨C, hC, hp⟩ := hP ε hε
  exact ⟨C, hC, fun G _ _ hg => hp G (h G hg)⟩

theorem class_two_halves_subpower (ha : AbelianSubpower) : GroupSubpower ClassTwoHalves :=
  (bilateral_subpower ha).of_imp fun _ _ _ => Central.bilateral_of_halves

theorem odd_class_two_subpower (ha : AbelianSubpower) : OddClassTwoSubpower :=
  (class_two_halves_subpower ha).of_imp fun _ _ _ h =>
    Central.halves_of_odd_quotient h.1 h.2

theorem odd_commutator_subpower (ha : AbelianSubpower) : OddCommutatorSubpower :=
  (class_two_halves_subpower ha).of_imp fun _ _ _ h =>
    Central.halves_of_odd_commutators h.1 h.2

theorem class_two_odd_order_subpower (ha : AbelianSubpower) :
    GroupSubpower (fun G _ => ClassTwo G ∧ Odd (Nat.card G)) :=
  (class_two_halves_subpower ha).of_imp fun _ _ _ h => Central.halves_of_odd h.1 h.2

lemma bilateral_productClosed : Products.ProductClosed Bilateral where
  pi := by
    intro n T _ _ h
    unfold Bilateral at h
    choose L R h1 h2 using h
    exact ⟨fun x i => L i (x i), fun x i => R i (x i), fun x => funext fun i => h1 i (x i),
      fun x y z => funext fun i => h2 i (x i) (y i) (z i)⟩
  prod := by
    intro U V _ _ _ _ hu hv
    obtain ⟨L, R, h1, h2⟩ := hu
    obtain ⟨L', R', h1', h2'⟩ := hv
    exact ⟨Prod.map L L', Prod.map R R', fun x => Prod.ext (h1 x.1) (h1' x.2),
      fun x y z => Prod.ext (h2 x.1 y.1 z.1) (h2' x.2 y.2 z.2)⟩

theorem bilateral_cover_subpower (ha : AbelianSubpower) : GroupCoverSubpower Bilateral :=
  group_cover_subpower bilateral_productClosed (bilateral_subpower ha)

lemma halves_productClosed : Products.ProductClosed ClassTwoHalves where
  pi := by
    intro n T _ _ h
    constructor
    · intro x y
      refine Subgroup.mem_center_iff.mpr fun z => funext fun i => ?_
      exact Subgroup.mem_center_iff.mp ((h i).1 (x i) (y i)) (z i)
    intro x
    choose a ha using fun i => (h i).2 (x i)
    exact ⟨a, Subgroup.mem_center_iff.mpr fun z =>
      funext fun i => Subgroup.mem_center_iff.mp (ha i) (z i)⟩
  prod := by
    intro U V _ _ _ _ hu hv
    constructor
    · intro x y
      exact Subgroup.mem_center_iff.mpr fun z => Prod.ext
        (Subgroup.mem_center_iff.mp (hu.1 x.1 y.1) z.1)
        (Subgroup.mem_center_iff.mp (hv.1 x.2 y.2) z.2)
    intro x
    obtain ⟨a, ha⟩ := hu.2 x.1
    obtain ⟨b, hb⟩ := hv.2 x.2
    exact ⟨(a, b), Subgroup.mem_center_iff.mpr fun z => Prod.ext
      (Subgroup.mem_center_iff.mp ha z.1) (Subgroup.mem_center_iff.mp hb z.2)⟩

theorem class_two_halves_cover_subpower (ha : AbelianSubpower) :
    ClassTwoHalvesCoverSubpower :=
  group_cover_subpower halves_productClosed (class_two_halves_subpower ha)

theorem class_two_halves_cover_subpower_on (ha : AbelianSubpower) :
    GroupCoverSubpowerOn ClassTwoHalves :=
  group_cover_subpower_on halves_productClosed (class_two_halves_subpower ha)

end LogRank
