module

public import LogRank.AltSlots.Quotient
public import LogRank.AltProjective.Basic
public import Mathlib.GroupTheory.IsPerfect

/-!
# Large simple products and their perfect covers
-/

@[expose] public section
noncomputable section
namespace LogRank.AltSlots
open GroupEntropy Interaction.Clifford Finset Module
open scoped Classical Matrix InnerProductSpace ComplexConjugate

namespace Avoids

variable {S Q : Type} [Group S] [Group Q] {B : ℝ}

theorem of_surjective (h : Avoids S B) {p : S →* Q} (hp : Function.Surjective p) :
    Avoids Q B := by
  intro D _ _ hd f x
  obtain ⟨s,rfl⟩ := hp x
  exact h D hd (f.comp p) s

theorem map {H : Subgroup S} (h : Avoids H B) (p : S →* Q) : Avoids (H.map p) B :=
  of_surjective h (p.subgroupMap_surjective H)

/-- A nonabelian simple group of sufficiently high order cannot occur
even as a subgroup of a target with section bound B. -/
theorem simple [IsSimpleGroup Q] (hn : ¬ IsMulCommutative Q)
    (hb : B < Real.log (Nat.card Q : ℝ)) : Avoids Q B := by
  intro D _ _ hd f x
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal f.ker with h|h
  · have hh := hd.of_injective f (f.ker_eq_bot_iff.mp h)
    exact (hb.not_ge (hh ⊤ Q hn (Subgroup.topEquiv (G := Q)).toMonoidHom
      (Subgroup.topEquiv (G := Q)).surjective)).elim
  exact MonoidHom.mem_ker.mp (h.symm ▸ Subgroup.mem_top x)

theorem pi {I : Type} [Finite I] {Q : I → Type} [∀ i, Group (Q i)]
    (h : ∀ i, Avoids (Q i) B) : Avoids (∀ i, Q i) B := by
  intro D _ _ hd f x
  have hf : f = 1 := MonoidHom.pi_ext fun i y =>
    h i D hd (f.comp (MonoidHom.mulSingle Q i)) y
  rw [hf]
  rfl

theorem alternating {α : Type} [Fintype α] [DecidableEq α] (h : 5 ≤ Fintype.card α)
    (hb : B < Real.log (Nat.card (alternatingGroup α) : ℝ)) :
    Avoids (alternatingGroup α) B := by
  rw [← Nat.card_eq_fintype_card] at h
  have := alternatingGroup.isSimpleGroup h
  have : Group.IsPerfect (alternatingGroup α) :=
    Group.isPerfect_def.mpr (commutator_alternatingGroup_eq_top h)
  exact simple (Group.IsPerfect.not_isMulCommutative _) hb

/-- A perfect cover with solvable kernel has no new maps to groups
with bounded simple sections. Indeed any such image equals the image
of the kernel and hence is both solvable and perfect. -/
theorem cover [Group.IsPerfect S] {p : S →* Q} (hp : Function.Surjective p)
    (hk : Group.IsSolvable p.ker) (ha : Avoids Q B) : Avoids S B := by
  intro D _ _ hd f s
  let K := p.ker.map f.rangeRestrict
  have : K.Normal := p.normal_ker.map _ f.rangeRestrict_surjective
  let q := QuotientGroup.mk' K
  have hker : p.ker ≤ (q.comp f.rangeRestrict).ker :=
    fun x hx => (QuotientGroup.eq_one_iff (f.rangeRestrict x)).mpr
      (Subgroup.mem_map.mpr ⟨x,hx,rfl⟩)
  obtain ⟨g,hg⟩ := factor_through p hp (q.comp f.rangeRestrict) hker
  have hs : Function.Surjective (f.rangeRestrict.comp p.ker.subtype) := by
    intro y
    obtain ⟨x,rfl⟩ := f.rangeRestrict_surjective y
    have hm : f.rangeRestrict x ∈ K :=
      (QuotientGroup.eq_one_iff _).mp ((hg x).symm.trans
        (ha _ ((hd.subgroup f.range).quotient K) g (p x)))
    obtain ⟨u,hu,he⟩ := Subgroup.mem_map.mp hm
    exact ⟨⟨u,hu⟩,he⟩
  have hp' := Group.IsPerfect.range f
  rcases subsingleton_or_nontrivial f.range with h|h
  · exact congrArg Subtype.val (Subsingleton.elim (f.rangeRestrict s) 1)
  exact (Group.IsPerfect.not_isSolvable f.range (Group.isSolvable_of_surjective hs)).elim

end Avoids

end LogRank.AltSlots
