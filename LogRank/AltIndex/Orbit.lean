module
public import LogRank.AltIndex.Binomial

/-! A product of binomial coefficients injects into the coset set. -/
@[expose] public section
noncomputable section
namespace LogRank.AltIndex
open AltProjective Sections Equiv Finset Subgroup Real
open scoped Classical Pointwise commutatorElement

variable {α : Type} [Fintype α] [DecidableEq α]

variable {I : Type} [Fintype I] {H : Subgroup (I → alternatingGroup α)}

lemma move_set {s t : Finset α} (hs : 2 ≤ s.card) (ht : s.card = t.card) :
    ∃ g : alternatingGroup α, g • s = t := by
  obtain ⟨g,hg⟩ := AltTuple.conj_blocks (B := fun _ : Unit => s) (C := fun _ : Unit => t)
    (fun i j h => (h (Subsingleton.elim i j)).elim)
    (fun i j h => (h (Subsingleton.elim i j)).elim) (fun _ => ht) (fun _ => hs)
  exact ⟨g,hg ()⟩

theorem orbit_price (W : I → Finset α) (hw : ∀ i, 2 ≤ (W i).card)
    (hf : ∀ g ∈ H, ∀ i, (g i) • W i = W i) :
    (∏ i, (Fintype.card α).choose ((W i)ᶜ.card)) ≤ H.index := by
  let P := fun i => powersetCard (W i).card (univ : Finset α)
  have he (C : ∀ i, P i) : ∃ g : I → alternatingGroup α, ∀ i, (g i) • W i = (C i).val := by
    choose g hg using fun i => move_set (hw i) (mem_powersetCard.mp (C i).property).2.symm
    exact ⟨g,hg⟩
  choose g hg using he
  have ht : Nat.card (∀ i, P i) ≤ H.index := by
    rw [index_eq_card]
    apply Nat.card_le_card_of_injective (fun C => QuotientGroup.mk (s := H) (g C))
    intro C D h
    ext i : 1
    apply Subtype.ext
    have hh := hf _ (QuotientGroup.eq.mp h) i
    change ((g C i)⁻¹ * g D i) • W i = W i at hh
    rw [mul_smul,inv_smul_eq_iff,hg,hg] at hh
    exact hh.symm
  rw [Nat.card_eq_fintype_card,Fintype.card_pi] at ht
  refine le_trans (le_of_eq ?_) ht
  refine prod_congr rfl fun i _ => ?_
  rw [Fintype.card_coe,show P i = _ from rfl,card_powersetCard,card_univ,card_compl]
  exact Nat.choose_symm (card_le_univ (W i))

end LogRank.AltIndex
