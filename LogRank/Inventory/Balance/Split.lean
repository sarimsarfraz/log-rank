module

public import LogRank.Inventory.Balance.Partition

/-! A maximizing partition of a product can be split without loss
unless a mixed block outweighs the product of its portions. This holds
for multisets, so repeated variables require no symmetry trick. -/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.Balance

variable {V : Type} {t : Weights V} {x y e f : Multiset V} {r : ℝ}

def Splits (t : Weights V) (e f : Multiset V) : Prop :=
  ∀ a ≤ e, ∀ b ≤ f, a ≠ 0 → b ≠ 0 → t (a + b) ≤ t a * t b

lemma Splits.mono (h : Splits t e f) (hx : x ≤ e) (hy : y ≤ f) : Splits t x y :=
  fun _ ha _ hb => h _ (ha.trans hx) _ (hb.trans hy)

variable [DecidableEq V]

lemma split_add (h : x + y = e + f) :
    ∃ a ≤ e, ∃ b ≤ f, x = a + b ∧ y = (e - a) + (f - b) := by
  have hx : x ≤ e + f := h ▸ Multiset.le_add_right x y
  let b := x - e
  let a := x - b
  have hb : b ≤ f := Multiset.sub_le_iff_le_add'.mpr hx
  have ha : a ≤ e := by
    apply Multiset.le_iff_count.mpr
    intro v
    simp only [a, b, Multiset.count_sub]
    omega
  have he : a + b = x := Multiset.sub_add_cancel (Multiset.sub_le_self _ _)
  refine ⟨a, ha, b, hb, he.symm, ?_⟩
  apply add_right_cancel (b := x)
  rw [add_comm y x, h]
  conv_rhs => rw [← he, add_add_add_comm, Multiset.sub_add_cancel ha, Multiset.sub_add_cancel hb]

lemma Splits.one (h : Splits t e f) (hx : x ≤ e) (hy : y ≤ f) (hn : x + y ≠ 0) :
    t (x + y) ≤ t.M x * t.M y := by
  by_cases h₁ : x = 0
  · subst x
    simpa using t.self_le hn
  by_cases h₂ : y = 0
  · subst y
    simpa using t.self_le hn
  exact (h _ hx _ hy h₁ h₂).trans
    (mul_le_mul (t.self_le h₁) (t.self_le h₂) (t.nn _) (t.M_nn _))

lemma Cost.split_bound (h : Cost t x r) (he : x = e + f) (hs : Splits t e f) :
    r ≤ t.M e * t.M f := by
  induction h generalizing e f with
  | nil =>
    have h₁ : e = 0 := Multiset.le_zero.mp (he.symm ▸ Multiset.le_add_right e f)
    have h₂ : f = 0 := Multiset.le_zero.mp (he.symm ▸ Multiset.le_add_left f e)
    simp [h₁, h₂]
  | @cons x y v hx hv ih =>
    obtain ⟨a, ha, b, hb, h₁, h₂⟩ := split_add he
    have h₃ := ih h₂ (hs.mono (Multiset.sub_le_self _ _) (Multiset.sub_le_self _ _))
    rw [h₁] at hx ⊢
    refine (mul_le_mul (hs.one ha hb hx) h₃ hv.nonneg
      (mul_nonneg (t.M_nn _) (t.M_nn _))).trans ?_
    rw [mul_comm, mul_mul_mul_comm]
    refine (mul_le_mul (t.super _ _) (t.super _ _) (mul_nonneg (t.M_nn _) (t.M_nn _))
      (t.M_nn _)).trans_eq ?_
    rw [Multiset.sub_add_cancel ha, Multiset.sub_add_cancel hb]

lemma Splits.exact (h : Splits t e f) : t.M (e + f) = t.M e * t.M f :=
  le_antisymm ((t.best _).split_bound rfl h) (t.super _ _)

end LogRank.Balance
