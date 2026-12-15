module

public import LogRank.GroupFusion.Assemble
public import LogRank.GroupFusion.Kernel

/-!
Use a separate list at each output coordinate. Even if a single label
and the total key leave the other label ambiguous, both lists together
leave at most `R ^ 2` pairs.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.GroupFusion

open Parent Fusion

variable {A I M X Y : Type} [Fintype A] [AddCommMonoid M] {key : A → M}
  {p : A → ℝ} {Q : A → A → A → A → ℝ}
  {W : (I → A) → A → A → ℝ} {cost : A → A → ℝ}
  {E : (I → A) → Prop} {g h : (I → A) → A} {τ ε t : ℝ} {N R : ℕ}

def Heavy (f : A → A → ℝ) (t : ℝ) : Prop := ∃ a b, t ≤ f a b

private lemma mark_sum (L : Finset A) : ∑ a, mark (a ∈ L) = (L.card : ℝ) := by
  calc
    _ = ∑ a, if a ∈ L then (1 : ℝ) else 0 :=
      sum_congr rfl fun a _ => by by_cases h : a ∈ L <;> simp [h]
    _ = _ := by rw [← sum_filter]; simp

lemma light_lists {f q : A → A → ℝ} (hq : ∀ a b, 0 ≤ q a b) (hdom : ∀ a b, f a b ≤ q a b)
    (hl : ¬ Heavy f t) (ht : 0 ≤ t) (L K : Finset A) (hL : L.card ≤ R) (hK : K.card ≤ R) :
    (∑ a, ∑ b, f a b) ≤
      (∑ a, ∑ b, q a b * (mark (a ∉ L) + mark (b ∉ K))) + (R : ℝ) ^ 2 * t := by
  let Z := fun a b => q a b * (mark (a ∉ L) + mark (b ∉ K))
  calc
    _ ≤ ∑ a, ∑ b, (Z a b + mark (a ∈ L) * mark (b ∈ K) * t) := by
      refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
      by_cases ha : a ∈ L <;> by_cases hb : b ∈ K
      · have h := (lt_of_not_ge (fun he => hl ⟨a, b, he⟩)).le
        simpa [Z, ha, hb] using (show f a b ≤ t from h)
      · simpa [Z, ha, hb] using hdom a b
      · simpa [Z, ha, hb] using hdom a b
      · simp only [Z, ha, hb, not_false_eq_true, mark_true, mark_false, zero_mul, add_zero]
        exact (hdom _ _).trans (le_mul_of_one_le_right (hq _ _) (by norm_num))
    _ = (∑ a, ∑ b, Z a b) + (L.card : ℝ) * K.card * t := by
      simp only [sum_add_distrib, ← sum_mul, ← mul_sum, mark_sum]
    _ ≤ _ := by
      rw [sq]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul (Nat.cast_le.mpr hL) (Nat.cast_le.mpr hK)
          (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ht)

variable [Fintype X] [Fintype Y]

def miss (key : A → M) (i : X) (j : Y) (L K : M → Finset A)
    (x : X → A) (y : Y → A) : ℝ :=
  let S := (∑ r, key (x r)) + ∑ s, key (y s)
  mark (x i ∉ L S) + mark (y j ∉ K S)

omit [Fintype A] in
lemma miss_nn (key : A → M) (i : X) (j : Y) (L K : M → Finset A)
    (x : X → A) (y : Y → A) : 0 ≤ miss key i j L K x y :=
  add_nonneg (mark_nonneg _) (mark_nonneg _)

variable [DecidableEq X] [DecidableEq Y]

lemma lists_for_pair (hl : KeyLists key p N R ε)
    (hN : Fintype.card X + Fintype.card Y = N) (i : X) (j : Y) :
    ∃ L K : M → Finset A, (∀ a, (L a).card ≤ R) ∧ (∀ a, (K a).card ≤ R) ∧
      avg (iid p) (fun x => avg (iid p) (fun y => miss key i j L K x y)) ≤ 2 * ε := by
  have each (r : X ⊕ Y) : ∃ L : M → Finset A, (∀ a, (L a).card ≤ R) ∧
      avg (iid p) (fun z : X ⊕ Y → A => mark (z r ∉ L (∑ s, key (z s)))) ≤ ε := by
    obtain ⟨L, hL, hmiss⟩ := hl (X ⊕ Y) (by rw [Fintype.card_sum, hN]) r
    refine ⟨L, hL, le_trans (le_of_eq ?_) hmiss⟩
    apply sum_congr rfl
    intro z _
    by_cases hz : z r ∈ L (∑ s, key (z s)) <;> simp [hz, -Fintype.sum_sum_type]
  obtain ⟨L, hL, h₁⟩ := each (.inl i)
  obtain ⟨K, hK, h₂⟩ := each (.inr j)
  refine ⟨L, K, hL, hK, ?_⟩
  rw [avg_join] at h₁ h₂
  simpa only [miss, avg_add, Sum.elim_inl, Sum.elim_inr, key_join, two_mul] using
    add_le_add h₁ h₂

/-- The charge on the incoming pair plus the costs of missing either list. -/
def penalty (key : A → M) (Q : A → A → A → A → ℝ) (cost : A → A → ℝ)
    (i : X) (j : Y) (L K : M → Finset A) (x : X → A) (y : Y → A) : ℝ :=
  cost (x i) (y j) + kernel Q i j (miss key i j L K) x y

lemma penalty_nn (hq : KeySwap key p Q) (hw : KeyRetention p E g h Q W cost τ ε)
    (i : X) (j : Y) (L K : M → Finset A) (x : X → A) (y : Y → A) :
    0 ≤ penalty key Q cost i j L K x y :=
  add_nonneg (hw.cost_nonneg _ _) (key_kernel_nonneg hq _ _ _ (miss_nn _ _ _ _ _) _ _)

lemma penalty_bound (hp : IsLaw p) (hq : KeySwap key p Q) (hw : KeyRetention p E g h Q W cost τ ε)
    (i : X) (j : Y) (L K : M → Finset A)
    (hm : avg (iid p) (fun x => avg (iid p) (fun y => miss key i j L K x y)) ≤ 2 * ε) :
    avg (iid p) (fun x => avg (iid p) (fun y => penalty key Q cost i j L K x y)) ≤ 3 * ε := by
  have hk := (key_kernel_bound hp hq i j _ (miss_nn key i j L K)).trans hm
  have hc : avg (iid p) (fun x => avg (iid p) (fun y => cost (x i) (y j))) ≤ ε := by
    simp only [avg_coord hp j (cost _), avg_coord hp i (fun a => avg p (cost a))]
    simpa only [avg, mul_sum, mul_assoc] using hw.cost_bound
  simp only [penalty, avg_add]
  linarith only [hc, hk]

/-- A row can retain mass by offering a heavy pair, by missing a list,
or by using the at most `R^2` listed pairs. -/
lemma atom_budget (hq : KeySwap key p Q) (hw : KeyRetention p E g h Q W cost τ ε)
    (ht : 0 ≤ t) (i : X) (j : Y) (L K : M → Finset A)
    (hL : ∀ a, (L a).card ≤ R) (hK : ∀ a, (K a).card ≤ R)
    (x : X → A) (y : Y → A) (z : I → A) (hz : E z) (hx : x i = g z) (hy : y j = h z) :
    τ ≤ penalty key Q cost i j L K x y + (R : ℝ) ^ 2 * t + mark (Heavy (W z) t) := by
  have hd (a b : A) : W z a b ≤ Q (x i) (y j) a b := by
    rw [hx, hy]
    exact hw.dominated z hz a b
  have ha := hw.ample z hz
  rw [← hx, ← hy] at ha
  unfold penalty
  by_cases hl : Heavy (W z) t
  · rw [mark_true hl]
    have hr : (∑ a, ∑ b, W z a b) ≤ 1 :=
      (sum_le_sum fun a _ => sum_le_sum fun b _ => hd a b).trans (hq.row _ _)
    have hk := key_kernel_nonneg hq i j _ (miss_nn key i j L K) x y
    linarith only [ha, hr, hk, mul_nonneg (sq_nonneg (R : ℝ)) ht]
  rw [mark_false hl, add_zero]
  let S := (∑ r, key (x r)) + ∑ s, key (y s)
  have hk : kernel Q i j (miss key i j L K) x y =
      ∑ a, ∑ b, Q (x i) (y j) a b * (mark (a ∉ L S) + mark (b ∉ K S)) := by
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    by_cases he : Q (x i) (y j) a b = 0
    · simp [he]
    · simp only [miss, repl_at, key_replace_totals key i j x y (hq.preserves _ _ _ _ he), S]
  rw [hk, add_assoc]
  exact ha.trans (add_le_add le_rfl
    (light_lists (hq.nonneg _ _) hd hl ht _ _ (hL S) (hK S)))

end LogRank.GroupFusion
