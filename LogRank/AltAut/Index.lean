module
public import LogRank.AltAut.Jordan
public import LogRank.AltTuple.Blocks

/-! An intransitive subgroup of the alternating group of index at most the degree fixes a point. -/
@[expose] public section
noncomputable section
namespace LogRank.AltAut
open Equiv Equiv.Perm Finset
open scoped Classical Pointwise

open Subgroup MulAction
open scoped Nat commutatorElement

variable {α : Type} [Fintype α] [DecidableEq α]

lemma choose_mid {k n : ℕ} (hk : 2 ≤ k) (h : k ≤ n/2) : n.choose 2 ≤ n.choose k := by
  induction k, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

lemma choose_strict {k n : ℕ} (hn : 7 ≤ n) (hk : 2 ≤ k) (h : k+2 ≤ n) :
    n < n.choose k := by
  have hs : n < n.choose 2 := by
    rw [Nat.choose_two_right]
    have hh := Nat.mul_le_mul_left n (show 4 ≤ n-1 by omega)
    omega
  refine hs.trans_le ?_
  by_cases he : k ≤ n/2
  · exact choose_mid hk he
  rw [← Nat.choose_symm (show k ≤ n by omega)]
  exact choose_mid (by omega) (by omega)

variable {H : Subgroup (alternatingGroup α)}

lemma subset_index (W : Finset α) (hw : 2 ≤ W.card)
    (hf : ∀ g ∈ H, g • W = W) : (Fintype.card α).choose W.card ≤ H.index := by
  let P := powersetCard W.card (univ : Finset α)
  have he (s : P) : ∃ g : alternatingGroup α, g • W = s.val := by
    have h := (mem_powersetCard.mp s.property).2.symm
    obtain ⟨g,hg⟩ := AltTuple.conj_blocks (B := fun _ : Unit => W) (C := fun _ : Unit => s.val)
      (fun i j he => (he (Subsingleton.elim i j)).elim)
      (fun i j he => (he (Subsingleton.elim i j)).elim) (fun _ => h) (fun _ => hw)
    exact ⟨g,hg ()⟩
  choose g hg using he
  have ht : Nat.card P ≤ H.index := by
    rw [index_eq_card]
    apply Nat.card_le_card_of_injective (fun s => QuotientGroup.mk (s := H) (g s))
    intro s t h
    apply Subtype.ext
    have hh := hf _ (QuotientGroup.eq.mp h)
    rw [mul_smul,inv_smul_eq_iff,hg,hg] at hh
    exact hh.symm
  rwa [Nat.card_eq_fintype_card,Fintype.card_coe,show P = _ from rfl,card_powersetCard,
    card_univ] at ht

lemma intransitive_fixed (hn : 7 ≤ Fintype.card α) (hi : H.index ≤ Fintype.card α)
    (ht : ¬ IsPretransitive (H.map (alternatingGroup α).subtype) α) :
    ∃ y : α, ∀ g ∈ H, g • y = y := by
  let K := H.map (alternatingGroup α).subtype
  rw [isPretransitive_iff] at ht
  push Not at ht
  obtain ⟨x,y,hxy⟩ := ht
  let W := (orbit K x).toFinset
  have hx : x ∈ W := Set.mem_toFinset.mpr (mem_orbit_self x)
  have hy : y ∈ Wᶜ := by
    rw [mem_compl]
    intro he
    obtain ⟨g,hg⟩ := Set.mem_toFinset.mp he
    exact hxy g hg
  have hf : ∀ g ∈ H, g • W = W := by
    intro g hg
    refine eq_of_subset_of_card_le ?_ (by rw [card_smul_finset])
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_smul_finset.mp hz
    obtain ⟨p,hp⟩ := Set.mem_toFinset.mp hw
    let q : K := ⟨g,⟨g,hg,rfl⟩⟩
    exact Set.mem_toFinset.mpr ⟨q*p,(mul_smul q p x).trans (congrArg (q • ·) hp)⟩
  have h₁ : 0 < W.card := card_pos.mpr ⟨x,hx⟩
  have h₂ : 0 < Wᶜ.card := card_pos.mpr ⟨y,hy⟩
  by_cases hW : W.card = 1
  · obtain ⟨z,hz⟩ := card_eq_one.mp hW
    refine ⟨z,fun g hg => ?_⟩
    have he := hf g hg
    rwa [hz,smul_finset_singleton,singleton_inj] at he
  have hle := (subset_index W (by omega) hf).trans hi
  have hh : Wᶜ.card = 1 := by
    have h := W.card_add_card_compl
    by_contra he
    exact (choose_strict hn (by omega : 2 ≤ W.card) (by omega)).not_ge hle
  obtain ⟨z,hz⟩ := card_eq_one.mp hh
  refine ⟨z,fun g hg => ?_⟩
  apply mem_singleton.mp
  rw [← hz,mem_compl]
  intro he
  have h : z ∈ g⁻¹ • W := mem_smul_finset.mpr ⟨_,he,inv_smul_smul _ _⟩
  rw [hf _ (H.inv_mem hg)] at h
  exact mem_compl.mp (show z ∈ Wᶜ by rw [hz]; exact mem_singleton_self _) h

end LogRank.AltAut
