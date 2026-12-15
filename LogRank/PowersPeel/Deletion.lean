module
public import LogRank.PowersPeel.Grid
public import LogRank.PowersPeel.Compress

/-!
# Peeling with an area potential

After n further deletions the area is bounded by the current area
times exp(−n exp(−A)). The sets in a surviving nonempty rectangle
have integral cardinalities, so an upper bound below one suffices.
-/
@[expose] public section
noncomputable section
namespace LogRank.PowersPeel
open Finset Fractional Real
open scoped Classical

variable {X Y : Type} {f : X → Y → Bool}
variable {S U : Finset X} {T W : Finset Y} {B n : ℕ} {A : ℝ}

def Ready (f : X → Y → Bool) (S : Finset X) (T : Finset Y) (A : ℝ) (B : ℕ) : Prop :=
  On f S T B ∨
  (∃ U ⊆ S, exp (-A) * S.card ≤ (U.card:ℝ) ∧ On f U T B) ∨
  (∃ W ⊆ T, exp (-A) * T.card ≤ (W.card:ℝ) ∧ On f S W B)

def Small (S : Finset X) (T : Finset Y) (A : ℝ) (n : ℕ) : Prop :=
  (S.card:ℝ) * T.card * exp (-(n:ℝ)*exp (-A)) < 1

lemma Small.flip (h : Small S T A n) : Small T S A n := by
  unfold Small at *
  rwa [mul_comm (T.card:ℝ)]

lemma Small.subtract (h : Small S T A (n+1)) (hu : U ⊆ S)
    (he : exp (-A)*S.card ≤ (U.card:ℝ)) : Small (S \ U) T A n := by
  have hc : ((S \ U).card:ℝ) = (S.card:ℝ) - U.card := by
    rw [card_sdiff_of_subset hu,Nat.cast_sub (card_le_card hu)]
  have hd : ((S \ U).card:ℝ) ≤ (S.card:ℝ) * exp (-exp (-A)) := by
    rw [hc]
    linarith only [he,mul_le_mul_of_nonneg_left (add_one_le_exp (-exp (-A)))
      (Nat.cast_nonneg S.card)]
  unfold Small at *
  rw [Nat.cast_succ,neg_add] at h
  refine lt_of_le_of_lt ?_ h
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _)) (exp_pos _).le).trans_eq ?_
  rw [add_mul,neg_one_mul,exp_add]
  ring

lemma Small.empty (h : Small S T A 0) (f : X → Y → Bool) (B : ℕ) : On f S T B := by
  unfold Small at h
  simp only [Nat.cast_zero,neg_zero,zero_mul,exp_zero,mul_one] at h
  refine ⟨_,Protocol.leaf false B,fun x hx y hy => ?_⟩
  have h₁ : 1 ≤ (S.card:ℝ) := Nat.one_le_cast.mpr (card_pos.mpr ⟨x,hx⟩)
  have h₂ : 1 ≤ (T.card:ℝ) := Nat.one_le_cast.mpr (card_pos.mpr ⟨y,hy⟩)
  exact (h.not_ge (one_le_mul_of_one_le_of_one_le h₁ h₂)).elim

lemma deletion (hr : ∀ U ⊆ S, ∀ W ⊆ T, Ready f U W A B)
    (hs : Small S T A n) : Grid f S T B n := by
  induction n generalizing S T with
  | zero => exact Grid.stop (hs.empty f B) _
  | succ n ih =>
    rcases hr S Subset.rfl T Subset.rfl with h|⟨U,hu,he,h⟩|⟨W,hw,he,h⟩
    · exact Grid.stop h _
    · refine Grid.rows (ih ?_ (hs.subtract hu he)) h
      exact fun _ ha => hr _ (ha.trans sdiff_subset)
    refine Grid.cols (ih ?_ (hs.flip.subtract hw he).flip) h
    exact fun _ ha _ hb => hr _ ha _ (hb.trans sdiff_subset)

variable {g : Bool → ℝ} {R : ℕ}

lemma ready (hR : rk g f S T ≤ R)
    (hc : ∀ U ⊆ S, ∀ W ⊆ T, R < 2 * rk g f U W → Choice g f U W A B)
    (ht : ∀ U ⊆ S, ∀ W ⊆ T, 2 * rk g f U W ≤ R → On f U W B) :
    ∀ U ⊆ S, ∀ W ⊆ T, Ready f U W A B := by
  intro U hu W hw
  rcases le_or_gt (2 * rk g f U W) R with h|h
  · exact Or.inl (ht _ hu _ hw h)
  have hr := (rk_mono hu hw).trans hR
  rcases hc U hu W hw h with h|⟨V,hv,he,hl⟩|⟨Z,hz,he,hl⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨V,hv,he,ht _ (hv.trans hu) _ hw (hl.trans hr)⟩)
  exact Or.inr (Or.inr ⟨Z,hz,he,ht _ hu _ (hz.trans hw) (hl.trans hr)⟩)

end LogRank.PowersPeel
