module
public import LogRank.TangentArity.Trial

/-! Estimates at a fixed point of the high-slot net. -/

@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker


open Prune ScaleTransfer.Coord

variable {A I X : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
  [Fintype X] {μ : Law X} {u : Signal μ I} {T R : Finset A}
  {F : Matrix (A → I) I ℝ} {u₀ : I} {i₀ : Fin T.card}
  {m n p E m₀ L Lr : ℕ} {S k q C D Z : ℝ}

namespace Trial
variable (h : Trial u F m n p E m₀ S k q C D Z L Lr)
include h

lemma trivial_axis (ht : T.card ≤ 1) (hr : R.card = 0)
    {y : Words I (T∪R)ᶜ → ℝ} (hy : vnorm y ≤ 1) :
    Usual μ q 80000 (SlotTests u F T R (accuracy S p) 5 (lift y)) := by
  let s := T ∪ R
  let M := contractY (Words I s) y * cutMatrix F s
  have hm : Op M q := ((contract_op _ hy).on_left (cutMatrix_op h.ready.1 _)).mono h.g.cap
  suffices hh : Usual μ q 80000 (fun x => vnorm (M *ᵥ u.v x) ≤ 5) from
    hh.mono fun x _ hx z hz w hw => (form_coarse hz.1 hw F (u.v x) y).trans hx
  have he : s.card ≤ 1 := (card_union_le T R).trans (by omega)
  by_cases hs : s.card = 0
  · have hd : Fintype.card (Words I s) = 1 := by rw [word_card,hs,pow_zero]
    exact (image_constant h.g.room h.regular h.iso hm h.g.dimension hd h.g.inverse).mono
      (fun _ _ hx => hx.trans (by linarith only [h.g.small]))
  have hb := (h.ready.2 s (by omega) (by have := h.g.order; omega)).2 (by omega)
  exact image_linear h.g.room h.regular h.iso hm (hb y hy)

lemma free_axis (ht : T.card ≤ R.card) (hp : R.card < p) (hr : 1 ≤ R.card)
    {y : Words I (T∪R)ᶜ → ℝ} (hy : vnorm y ≤ 1) :
    Usual μ q 80000 (SlotTests u F T R (accuracy S p)
      (S^(10*(T.card+R.card))+5*accuracy S p) (lift y)) := by
  let s := T ∪ R
  let M := contractY (Words I s) y * cutMatrix F s
  have hm : Op M (S^p) := (contract_op _ hy).on_left (cutMatrix_op h.ready.1 _)
  have hs : 1 ≤ s.card := hr.trans (card_le_card subset_union_right)
  have he : s.card ≤ T.card+R.card := card_union_le _ _
  have hb := (h.ready.2 s hs (by omega)).1
  obtain ⟨G,hg,h₁⟩ := hb y hy
  have hv := error_usual h.g.room h.regular ((hm.sub hg).mono (h.g.pair_cost (by omega)))
    h.g.inverse (image_mean h.iso h₁)
  refine hv.mono fun x hx hu z hz w hw => ?_
  refine (form_coarse hz.1 hw F (u.v x) y).trans ?_
  have h₀ := hg.apply (u.v x)
  rw [norm_unit _ _ hx,mul_one] at h₀
  have h₂ := vnorm_add (G *ᵥ u.v x) ((M-G) *ᵥ u.v x)
  rw [← Matrix.add_mulVec,add_sub_cancel] at h₂
  exact h₂.trans (add_le_add (h₀.trans (pow_le_pow_right₀ h.g.one (by omega))) hu)

theorem fixed (hd : Disjoint T R) (ht : T.card < p) (hr : R.card < p)
    {y : Words I (T∪R)ᶜ → ℂ} (hy : cnorm y ≤ 1) :
    Usual μ q 19997 (SlotTests u F T R (accuracy S p)
      (principal S Z T.card R.card / 2 + extra T.card) y) := by
  by_cases hg : 2 ≤ T.card ∧ R.card ≤ T.card
  · refine (h.grouped hd hg.1 ht.le (Or.inl hg.2) hy).mono fun _ _ hx => hx.mono ?_
    exact (div_le_div_of_nonneg_right (h.g.weighted_cost ht.le R.card)
      (by norm_num)).trans (le_add_of_nonneg_right (extra_nn _))
  by_cases hz : R.card = 0
  · have h₀ := tests_pair (j:=79999) h.g.room (fun b =>
      h.trivial_axis (T:=T) (by omega) hz ((axisPart_norm y b).trans hy))
    exact (h₀.weaken h.g.room (by decide)).mono fun _ _ hx =>
      hx.mono (h.g.early_cost (by omega) _)
  have h₀ := tests_pair (j:=79999) h.g.room (fun b =>
    h.free_axis (T:=T) (by omega) hr (by omega) ((axisPart_norm y b).trans hy))
  exact (h₀.weaken h.g.room (by decide)).mono fun _ _ hx =>
    hx.mono ((h.g.coarse_cost (by omega) (by omega)).trans (le_add_of_nonneg_right (extra_nn _)))

end Trial
end LogRank.TangentArity.Cut
