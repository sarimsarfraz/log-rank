module
public import LogRank.PermNormalizer.Packing
public import LogRank.Chief.Classify

/-!
# Index bound from an automorphism complement

Every coset of the minimal normal subgroup N is represented by an
element acting through the complement W. Two representatives with the
same action differ by a member of the centralizer. For an alternating
power, W has at most two local choices per coordinate and a coordinate
permutation.
-/

@[expose] public section
noncomputable section
namespace LogRank.PermNormalizer
open Subgroup Chief Sections LinearNormalizer MulAction Real
open scoped Classical commutatorElement

variable {D α : Type} [Group D] {r : ℕ} {B : ℝ}
open Equiv

lemma card_permuted {Q I : Type} [Group Q] [Finite Q] [Finite I]
    (C : Subgroup (MulAut Q)) :
    Nat.card (AltAut.permuted C I) ≤ Nat.card (Perm I) * Nat.card C ^ Nat.card I := by
  have code (a : AltAut.permuted C I) :
      ∃ p : Perm I, ∃ u : I → C, ∀ x i, a.val x i = (u i).val (x (p i)) := by
    obtain ⟨p,hp⟩ := a.property
    choose f hf he using hp
    exact ⟨p,fun i => ⟨f i,hf i⟩,fun x i => he i x⟩
  choose p u hu using code
  let f := fun a => (p a, u a)
  have hf : Function.Injective f := by
    intro a b h
    have hp : p a = p b := congrArg Prod.fst h
    have he : u a = u b := congrArg Prod.snd h
    apply Subtype.ext
    apply MulEquiv.ext
    intro x
    funext i
    rw [hu,hu,hp,he]
  simpa only [Nat.card_prod,Nat.card_fun] using Nat.card_le_card_of_injective f hf

lemma card_two (A : Type) [Fintype A] [DecidableEq A] :
    Nat.card (AltAut.two A) ≤ 2 := by
  let f : Bool → AltAut.two A := fun b =>
    if b then ⟨AltAut.odd A,Or.inr rfl⟩ else 1
  have hf : Function.Surjective f := by
    intro x
    rcases x.property with h|h
    · exact ⟨false,Subtype.ext h.symm⟩
    exact ⟨true,Subtype.ext h.symm⟩
  simpa using Nat.card_le_card_of_surjective f hf

lemma log_card_W (A I : Type) [Fintype A] [DecidableEq A] [Finite I] :
    log (Nat.card (AltAut.W A I) : ℝ) ≤ (Nat.card I : ℝ)^2 + 2 * Nat.card I := by
  have h : Nat.card (AltAut.W A I) ≤ Nat.card (Perm I) * 2 ^ Nat.card I :=
    (card_permuted (I := I) (AltAut.two A)).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (card_two A) _))
  refine (log_nat_mono Nat.card_pos h).trans ?_
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_two,log_mul (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (by positivity),log_pow]
  refine add_le_add (log_card_perm I) ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (log_le_self (by norm_num)) (Nat.cast_nonneg _)

lemma log_index [Finite D] {N : Subgroup D} {Q : Type} [Group Q] [Finite Q]
    {p : N →* Q} (h : Factor ⊥ N p) {W : Subgroup (MulAut Q)} (hs : Splits W) :
    log (N.index : ℝ) ≤ log (Nat.card (centralizer (N : Set D)) : ℝ) + log (Nat.card W : ℝ) := by
  let := h.upper
  let K := h.complement W
  have hsur : Function.Surjective ((QuotientGroup.mk' N).comp K.subtype) := by
    intro x
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective N x
    obtain ⟨y,hy,he⟩ := h.adjust hs a
    refine ⟨⟨a*y,he⟩,?_⟩
    change QuotientGroup.mk' N (a*y) = _
    rw [map_mul,show QuotientGroup.mk' N y = 1 from (QuotientGroup.eq_one_iff y).mpr hy,
      mul_one]
  have hc : N.index ≤ Nat.card K := Nat.card_le_card_of_surjective _ hsur
  let f := h.action.comp K.subtype
  have hf : f.range ≤ W := by
    rintro _ ⟨x,rfl⟩
    exact x.property
  have hk : f.ker.map K.subtype ≤ centralizer (N : Set D) := by
    rintro _ ⟨x,hx,rfl⟩
    have he : h.action x.val = 1 := MonoidHom.mem_ker.mp hx
    apply mem_centralizer_iff.mpr
    intro y hy
    let u : N := ⟨y,hy⟩
    have he' := h.action_apply x.val u
    rw [he,MulAut.one_apply] at he'
    have hh := congrArg Subtype.val (h.equiv_bot.1 he')
    exact (mul_inv_eq_iff_eq_mul.mp hh.symm).symm
  have hk' := card_le_of_le hk
  rw [card_map_of_injective K.subtype_injective] at hk'
  rw [← f.ker.card_mul_index,index_ker] at hc
  refine (log_nat_mono index_pos (hc.trans (Nat.mul_le_mul hk' (card_le_of_le hf)))).trans_eq ?_
  rw [Nat.cast_mul,log_mul (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]

end LogRank.PermNormalizer
