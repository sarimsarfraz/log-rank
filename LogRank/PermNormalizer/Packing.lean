module
public import LogRank.PermNormalizer.PrimitiveSpec
public import LogRank.Sections.Centralizer

/-!
# Packing simple factors in a transitive permutation group

In a faithful transitive action no nontrivial normal subgroup can
fix a point. The coordinate groups are therefore visible at every
point. Two coset packings bound the number of coordinates.
-/

@[expose] public section
noncomputable section
namespace LogRank.PermNormalizer
open Subgroup Chief Sections LinearNormalizer MulAction Real
open scoped Classical commutatorElement

variable {D α : Type} [Group D] {r : ℕ} {B : ℝ}

open Finset
variable [MulAction D α] [FaithfulSMul D α]

lemma normal_moving [IsPretransitive D α] (a : α)
    {N : Subgroup D} [hn : N.Normal] (h : N ≤ stabilizer D a) : N = ⊥ := by
  apply bot_unique
  intro x hx
  apply mem_bot.mpr
  refine eq_of_smul_eq_smul (α := α) fun b => ?_
  obtain ⟨g,rfl⟩ := exists_smul_eq D a b
  have he := mem_stabilizer_iff.mp (h (hn.conj_mem x hx g⁻¹))
  rw [inv_inv,mul_smul,mul_smul,inv_smul_eq_iff] at he
  rwa [one_smul]

lemma center_free [Finite α] [Nonempty α] (T : Subgroup D)
    [IsPretransitive T α] : Nat.card (centralizer (T : Set D)) ≤ Nat.card α := by
  let a := Classical.arbitrary α
  let f (x : centralizer (T : Set D)) : α := x.val • a
  refine Nat.card_le_card_of_injective f ?_
  intro x y h
  apply Subtype.ext
  refine eq_of_smul_eq_smul (α := α) fun b => ?_
  obtain ⟨g,rfl⟩ := exists_smul_eq T a b
  change x.val • (g.val • a) = y.val • (g.val • a)
  rw [← mul_smul,← mul_smul,← mem_centralizer_iff.mp x.property _ g.property,
    ← mem_centralizer_iff.mp y.property _ g.property,mul_smul,mul_smul]
  exact congrArg (fun b => g.val • b) h

section Coordinates
variable {S I : Type} [Group S] (e : (I → S) ≃* D)

def copy (i : I) : S →* D := e.toMonoidHom.comp (MonoidHom.mulSingle (fun _ => S) i)

lemma copy_inj (i : I) : Function.Injective (copy e i) := by
  intro x y h
  have he : e (Pi.mulSingle i x) = e (Pi.mulSingle i y) := h
  simpa using congrFun (e.injective he) i

lemma copy_normal (i : I) : (copy e i).range.Normal := by
  constructor
  rintro _ ⟨x,rfl⟩ g
  obtain ⟨z,rfl⟩ := e.surjective g
  refine ⟨z i * x * (z i)⁻¹,?_⟩
  change e (Pi.mulSingle i _) = e z * e (Pi.mulSingle i x) * (e z)⁻¹
  rw [← map_inv,← map_mul,← map_mul]
  apply congrArg e
  funext j
  by_cases h : j = i
  · subst j
    simp
  simp [Pi.mulSingle_eq_of_ne h]

lemma copy_commutes {i j : I} (h : i ≠ j) :
    (copy e i).range ≤ centralizer (copy e j).range := by
  rintro _ ⟨x,rfl⟩
  apply mem_centralizer_iff.mpr
  rintro _ ⟨y,rfl⟩
  change e (Pi.mulSingle j y) * e (Pi.mulSingle i x) =
    e (Pi.mulSingle i x) * e (Pi.mulSingle j y)
  rw [← map_mul,← map_mul]
  apply congrArg e
  funext k
  by_cases hk : k = i
  · subst k
    simp [Pi.mulSingle_eq_of_ne h]
  simp [Pi.mulSingle_eq_of_ne hk]

variable [IsSimpleGroup S]

lemma copy_ne_bot (i : I) : (copy e i).range ≠ ⊥ := by
  obtain ⟨x,hx⟩ := exists_ne (1:S)
  intro h
  have hmem : copy e i x ∈ (copy e i).range := ⟨x,rfl⟩
  rw [h,mem_bot] at hmem
  exact hx (copy_inj e i (hmem.trans (map_one _).symm))

lemma copy_perfect (hn : ¬ IsMulCommutative S) (i : I) :
    ⁅(copy e i).range,(copy e i).range⁆ = (copy e i).range := by
  have h := congrArg (Subgroup.map (copy e i)) (Subdirect.perfect hn)
  rwa [map_commutator,Subgroup.map_top] at h

lemma copies_injective (hn : ¬ IsMulCommutative S) :
    Function.Injective (fun i => (copy e i).range) := by
  intro i j h
  by_contra hne
  have he := commutator_eq_bot_iff_le_centralizer.mpr (copy_commutes e hne)
  change (copy e i).range = (copy e j).range at h
  rw [h,copy_perfect e hn] at he
  exact copy_ne_bot e j he

include e in
theorem power_count [Finite D] [Finite I] [Nonempty α] [IsPretransitive D α]
    (hn : ¬ IsMulCommutative S) :
    (Nat.card I:ℝ) ≤ 4 * log (Nat.card α:ℝ) := by
  let _ := Fintype.ofFinite I
  let a := Classical.arbitrary α
  let s := univ.image (fun i => (copy e i).range)
  have hc : Commutes s := by
    intro L hl K hk h
    obtain ⟨i,_,rfl⟩ := mem_image.mp hl
    obtain ⟨j,_,rfl⟩ := mem_image.mp hk
    exact copy_commutes e (fun he => h (he ▸ rfl))
  have hm : ∀ L ∈ s, ¬ ⁅L,L⁆ ≤ stabilizer D a := by
    intro L hl
    obtain ⟨i,_,rfl⟩ := mem_image.mp hl
    rw [copy_perfect e hn]
    have := copy_normal e i
    exact fun he => copy_ne_bot e i (normal_moving a he)
  have h := coset_bound hc hm
  rw [show s.card = Nat.card I by
    rw [Nat.card_eq_fintype_card,← card_univ]
    exact card_image_of_injective _ (copies_injective e hn),
    index_stabilizer,(isPretransitive_iff_orbit_eq_univ a).mp
      (inferInstance : IsPretransitive D α),Set.ncard_univ] at h
  exact h

end Coordinates
end LogRank.PermNormalizer
