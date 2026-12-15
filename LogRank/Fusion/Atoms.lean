module

public import LogRank.Fusion.Index
public import LogRank.Fusion.Kernel

/-! A short list and preservation of the sum force large atoms of the swap
kernel. The sum determines the second proposed label from the first. -/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.Fusion

open Parent

variable {A X Y : Type} [Fintype A] [AddCommGroup A]
  {p : A → ℝ} {σ : A → ℂ} {W : A → A → A → A → ℝ} {ε t : ℝ}
  {N R : ℕ}

def Heavy (W : A → A → A → A → ℝ) (t : ℝ) (a b : A) : Prop :=
  ∃ u v, t ≤ W a b u v

/-- For given old labels and given first new label there is at most
one possible value of the second new label. -/
lemma light_row (hw : Swap p σ W ε) (a b : A) (h : ¬ Heavy W t a b) (u : A) :
    ∑ v, W a b u v ≤ t := by
  rw [Fintype.sum_eq_single (a + b - u)]
  · exact (lt_of_not_ge (fun hle => h ⟨u, _, hle⟩)).le
  · intro v hv
    by_contra hn
    have hs := (hw.2.2.2.2.2 a b u v hn).1
    exact hv (by rw [hs, add_sub_cancel_left])

lemma light_list (hw : Swap p σ W ε) (a b : A) (h : ¬ Heavy W t a b) (ht : 0 ≤ t)
    (L : Finset A) (hL : L.card ≤ R) :
    (∑ u, ∑ v, W a b u v) ≤
      (∑ u, ∑ v, W a b u v * mark (u ∉ L)) + R * t := by
  calc
    _ ≤ ∑ u, ((∑ v, W a b u v * mark (u ∉ L)) + if u ∈ L then t else 0) := by
      apply sum_le_sum
      intro u _
      by_cases hu : u ∈ L
      · simpa [hu] using light_row hw a b h u
      · simp [hu]
    _ = (∑ u, ∑ v, W a b u v * mark (u ∉ L)) + L.card * t := by
      rw [sum_add_distrib, ← sum_filter]
      simp
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hL) ht)

variable [Fintype X] [Fintype Y]

def miss (i : X) (L : A → Finset A) (x : X → A) (y : Y → A) : ℝ :=
  mark (x i ∉ L ((∑ r, x r) + ∑ s, y s))

variable [DecidableEq X] [DecidableEq Y]

lemma list_for_pair (h : BroadLists p N R ε)
    (hN : Fintype.card X + Fintype.card Y = N) (i : X) :
    ∃ L : A → Finset A, (∀ a, (L a).card ≤ R) ∧
      avg (iid p) (fun x => avg (iid p) (fun y : Y → A => miss i L x y)) ≤ ε := by
  obtain ⟨L, hL, hmiss⟩ := h (X ⊕ Y) (by rw [Fintype.card_sum, hN]) (.inl i)
  refine ⟨L, hL, ?_⟩
  let F := fun z : X ⊕ Y → A => mark (z (.inl i) ∉ L (∑ j, z j))
  have he : avg (iid p) F ≤ ε := by
    refine le_trans (le_of_eq ?_) hmiss
    apply sum_congr rfl
    intro z _
    by_cases hz : z (.inl i) ∈ L (∑ j, z j) <;> simp [F, hz, -Fintype.sum_sum_type]
  rw [avg_join] at he
  simpa only [F, Sum.elim_inl, sum_join, miss] using he

/-- The row deficit plus the weight assigned to unlisted proposals. -/
def penalty (W : A → A → A → A → ℝ) (i : X) (j : Y) (L : A → Finset A)
    (x : X → A) (y : Y → A) : ℝ :=
  loss W (x i) (y j) + kernel W i j (miss i L) x y

lemma penalty_nonneg (hw : Swap p σ W ε) (i : X) (j : Y) (L : A → Finset A)
    (x : X → A) (y : Y → A) : 0 ≤ penalty W i j L x y :=
  add_nonneg (loss_nonneg hw _ _) (kernel_nonneg hw _ _ _ (fun _ _ => mark_nonneg _) _ _)

lemma penalty_bound (hp : IsLaw p) (hw : Swap p σ W ε) (i : X) (j : Y)
    (L : A → Finset A)
    (hmiss : avg (iid p) (fun x => avg (iid p) (fun y : Y → A => miss i L x y)) ≤ ε) :
    avg (iid p) (fun x => avg (iid p) (fun y => penalty W i j L x y)) ≤ 10 * ε := by
  have hk := kernel_bound hp hw i j (miss i L) (fun _ _ => mark_nonneg _)
  simp only [penalty, avg_add]
  linarith only [hk, hmiss, loss_bound hp hw i j]

/-- The current kernel row is heavy or nearly all its mass is charged
to the penalty, except for at most `R * t` on the list. -/
lemma atom_budget (hw : Swap p σ W ε) (ht : 0 ≤ t)
    (i : X) (j : Y) (L : A → Finset A) (hL : ∀ a, (L a).card ≤ R)
    (x : X → A) (y : Y → A) :
    1 ≤ penalty W i j L x y + R * t + mark (Heavy W t (x i) (y j)) := by
  by_cases h : Heavy W t (x i) (y j)
  · rw [mark_true h]
    exact le_add_of_nonneg_left
      (add_nonneg (penalty_nonneg hw i j L x y) (mul_nonneg (Nat.cast_nonneg _) ht))
  rw [mark_false h, add_zero]
  let S := L ((∑ r, x r) + ∑ s, y s)
  have hk : kernel W i j (miss i L) x y =
      ∑ a, ∑ b, W (x i) (y j) a b * mark (a ∉ S) := by
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    by_cases hw' : W (x i) (y j) a b = 0
    · simp [hw']
    · rw [miss, repl_at, replace_totals i j x y (hw.2.2.2.2.2 _ _ _ _ hw').1]
  unfold penalty loss
  rw [hk]
  linarith only [light_list hw _ _ h ht S (hL _)]

end LogRank.Fusion
