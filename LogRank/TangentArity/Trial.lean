module
public import LogRank.TangentArity.Rates
public import LogRank.TangentArity.SplitNet

/-! One prepared real coefficient in the absence of a product witness. -/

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

structure Trial (u : Signal μ I) (F : Matrix (A → I) I ℝ) (m n p E m₀ : ℕ)
    (S k q C D Z : ℝ) (L Lr : ℕ) : Prop where
  g : Budget I m n p E m₀ S k q C D Z L Lr
  count : (Fintype.card A:ℝ) ≤ S
  absent : NoProduct u q p (Fintype.card A) m₀ E
  iso : u.ensemble.Isotropic 2
  regular : Scalar μ k 1 u.v
  ready : Ready F S p

def SlotTests (u : Signal μ I) (F : Matrix (A → I) I ℝ) (T R : Finset A)
    (δ r : ℝ) (y : Words I (T∪R)ᶜ → ℂ) (x : X) : Prop :=
  ∀ z : I → ℂ, Diffuse u F δ z → ∀ w : Words I R → ℂ, cnorm w ≤ 1 →
    ‖form (lift (F *ᵥ u.v x)) T R z w y‖ ≤ r

omit [DecidableEq I] in
lemma SlotTests.mono {r r' δ : ℝ} {x : X} {y : Words I (T∪R)ᶜ → ℂ}
    (h : SlotTests u F T R δ r y x) (he : r ≤ r') : SlotTests u F T R δ r' y x :=
  fun z hz w hw => (h z hz w hw).trans he

omit [DecidableEq I] in
lemma tests_pair {r δ : ℝ} {j : ℕ} {y : Words I (T∪R)ᶜ → ℂ}
    (g : Room k q)
    (h : ∀ b, Usual μ q (j+1) (SlotTests u F T R δ r (lift (axisPart y b)))) :
    Usual μ q j (SlotTests u F T R δ (2*r) y) := by
  refine ((h true).and (h false) g).mono fun x _ hx z hz w hw => ?_
  exact form_parts fun b => by cases b; exact hx.2 z hz w hw; exact hx.1 z hz w hw

namespace Trial
variable (h : Trial u F m n p E m₀ S k q C D Z L Lr)
include h

lemma length (T : Finset A) : (T.card:ℝ) ≤ S :=
  (Nat.cast_le.mpr (card_le_univ T)).trans h.count

lemma rough {x : X} (hx : 0 < μ x) : cnorm (lift (F *ᵥ u.v x)) ≤ S^p := by
  rw [cnorm_lift]
  simpa only [mul_one] using h.ready.1.eval (unit u x hx)

lemma extract_close (ht : 2 ≤ T.card) (hp : T.card ≤ p)
    (hr : R.card ≤ T.card ∨ T.card = p)
    (u₀ : I) (i₀ : Fin T.card) {y : Words I (T∪R)ᶜ → ℝ} (hy : vnorm y ≤ 1) :
    let B := extract F (T∪R) (gather (T:=T) u₀ i₀ R) y
    ∃ G, Op G (S^(20*T.card)) ∧ hs2 (B-G) ≤ 12*Fintype.card I*(accuracy S p)^2 := by
  intro B
  have hg := gather_inj (T:=T) u₀ i₀ R
  rcases hr with hr|hr
  · have he := card_le_card (subset_union_left (s₁:=T) (s₂:=R))
    have he' := card_union_le T R
    have h₀ := (h.ready.2 (T∪R) (by omega) (by omega)).1
    obtain ⟨G,hG,hh⟩ := extract_approx h₀ hg hy
    exact ⟨G,hG.mono (pow_le_pow_right₀ h.g.one (by omega)),hh⟩
  refine ⟨B,(extract_op h.ready.1 hg hy).mono (pow_le_pow_right₀ h.g.one (by omega)),?_⟩
  rw [sub_self,hs2_tr,Matrix.mul_zero,trace_zero]
  positivity



theorem grouped_axis (hd : Disjoint T R) (ht : 2 ≤ T.card) (hp : T.card ≤ p)
    (hr : R.card ≤ T.card ∨ T.card = p)
    {y : Words I (T∪R)ᶜ → ℝ} (hy : vnorm y ≤ 1) :
    Usual μ q 19998
      (SlotTests u F T R (accuracy S p) (groupPrice S p m₀ E T.card) (lift y)) := by
  have hi : 0 < Fintype.card I :=
    PowersEntropy.State.rank_pos u.ensemble.state |>.trans_le (rank_le_card_height _)
  obtain ⟨u₀⟩ := Fintype.card_pos_iff.mp hi
  let i₀ : Fin T.card := ⟨0,by omega⟩
  have hf := extract_op h.ready.1 (gather_inj (T:=T) u₀ i₀ R) hy
  obtain ⟨G,hG,herr⟩ := h.extract_close ht hp hr u₀ i₀ hy
  have hm := NoProduct.close h.g.room h.absent h.regular h.iso ht hp
    ((h.length T).trans h.g.size) (W:=fun _ => I × Words I R)
    (fun _ => gather_card hd (by omega) hi)
    hf hG (one_le_pow₀ h.g.one) herr (h.g.pair_cost (by omega)) h.g.inverse
  exact hm.mono fun _ _ hx z hz w hw => form_group hd hx hy hz hw

theorem grouped (hd : Disjoint T R) (ht : 2 ≤ T.card) (hp : T.card ≤ p)
    (hr : R.card ≤ T.card ∨ T.card = p)
    {y : Words I (T∪R)ᶜ → ℂ} (hy : cnorm y ≤ 1) :
    Usual μ q 19997
      (SlotTests u F T R (accuracy S p) (Z/S^(2*T.card)/2) y) := by
  have hm := tests_pair (j:=19997) h.g.room (fun b =>
    h.grouped_axis hd ht hp hr ((axisPart_norm y b).trans hy))
  exact hm.mono fun _ _ hx => hx.mono (h.g.group_cost ht hp (h.length T))

end Trial
end LogRank.TangentArity.Cut
