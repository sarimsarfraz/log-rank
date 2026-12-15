module

public import LogRank.Fusion.Prune

/-! Select one heavy pair per surviving visible input. The kernel atom
bound controls the cost of replacing random output choices by these fixed
choices, uniformly over the auxiliary inputs. -/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.Fusion

open Parent

variable {A I U X Y : Type} [Fintype A] [AddCommGroup A]
  [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {p : A → ℝ} {σ : A → ℂ} {W : A → A → A → A → ℝ}
  {C D ε t β : ℝ} {N R n : ℕ} {E F : (I → A) → Prop}
  {g h a b : (I → A) → A}

namespace Batch

variable (B : Batch A I U X Y)

def replace (F : (I → A) → Prop) (a b : (I → A) → A) : Batch A I U X Y where
  i := B.i
  j := B.j
  ok z u := F z ∧ B.ok z u
  first z u := repl B.i (a z) (B.first z u)
  second z u := repl B.j (b z) (B.second z u)

omit [Fintype A] [DecidableEq I] [DecidableEq U] in
lemma replace_sound (hs : B.Sound E g h) (hu : ∀ z, F z → g z + h z = a z + b z) :
    (B.replace F a b).Sound F a b := by
  intro z u hzu
  obtain ⟨hz, hok⟩ := hzu
  obtain ⟨_, hx, hy, ht⟩ := hs _ _ hok
  refine ⟨hz, repl_at _ _ _, repl_at _ _ _, ?_⟩
  have he : B.first z u B.i + B.second z u B.j = a z + b z := by rw [hx, hy, hu _ hz]
  exact (replace_totals _ _ _ _ he).trans ht

omit [AddCommGroup A] [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y] in
lemma replace_share (p : A → ℝ) (a b : (I → A) → A) {z : I → A} (hz : F z) :
    (B.replace F a b).share p z = B.share p z := by
  simp only [share, replace, hz, true_and]

lemma replace_bound (hp : IsLaw p) (hw : Swap p σ W ε)
    (hs : B.Sound E g h) (hb : B.Bounded p C) (hC : 0 ≤ C)
    (ht : 0 < t) (hD : C * 6 ≤ t * D)
    (hweight : ∀ z, F z → t ≤ W (g z) (h z) (a z) (b z)) :
    (B.replace F a b).Bounded p D := by
  intro H hH
  apply le_of_mul_le_mul_left _ ht
  let M := avg (iid p) (fun x => avg (iid p) (H x))
  have hM : 0 ≤ M := avg_nonneg (law_iid hp) (fun x => avg_nonneg (law_iid hp) (hH x))
  calc
    _ ≤ avg (iid p) (fun z => avg (iid p) (fun u =>
        mark (B.ok z u) * kernel W B.i B.j H (B.first z u) (B.second z u))) := by
      simp only [← avg_smul, replace]
      apply avg₂_mono (law_iid hp) (law_iid hp)
      intro z u
      rw [mul_left_comm t]
      apply mark_le_mul
      · exact mul_nonneg (mark_nonneg _) (kernel_nonneg hw _ _ H hH _ _)
      · rintro ⟨hz, hok⟩
        obtain ⟨_, hx, hy, _⟩ := hs _ _ hok
        rw [mark_true hok, one_mul]
        apply kernel_atom hw _ _ _ hH
        rw [hx, hy]
        exact hweight z hz
    _ ≤ C * avg (iid p) (fun x => avg (iid p) (kernel W B.i B.j H x)) :=
      hb _ (kernel_nonneg hw _ _ _ hH)
    _ ≤ C * (6 * M) := mul_le_mul_of_nonneg_left (kernel_bound hp hw _ _ H hH) hC
    _ ≤ t * (D * M) := by
      rw [← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hD hM

/-- The choice only sees the old designated labels. In particular no
randomness or auxiliary input enters the functions `a` and `b`. -/
lemma finish (hp : IsLaw p) (hw : Swap p σ W ε)
    (hs : B.Sound E g h) (hb : B.Bounded p C) (hC : 0 ≤ C)
    (hU : Fintype.card U = n)
    (hN : Fintype.card X + Fintype.card Y = N)
    (hfull : Fintype.card X + Fintype.card Y = Fintype.card I + n)
    (hl : BroadLists p N R ε)
    (hβ : 0 < β) (ht : 0 < t)
    (hbudget : C * (10 * ε) + R * t + 2 * β ≤ avg (iid p) (B.share p))
    (hD : C * 6 ≤ t * D) (hD₀ : 0 ≤ D) (hDβ : 1 ≤ D * β) :
    ∃ (F : (I → A) → Prop) (a b : (I → A) → A),
      β ≤ mass p F ∧ (∀ z, F z → E z ∧ g z + h z = a z + b z ∧
        1 ≤ ‖σ (g z) * σ (h z) - σ (a z) * σ (b z)‖) ∧
      Cert p F a n D ∧ Cert p F b n D := by
  let F := B.selected p E g h W t β
  have hchoice (z : I → A) : ∃ a b, F z → t ≤ W (g z) (h z) a b := by
    by_cases hz : F z
    · obtain ⟨a, b, hw'⟩ := hz.2.1
      exact ⟨a, b, fun _ => hw'⟩
    · exact ⟨0, 0, fun he => (hz he).elim⟩
  choose a b hab using hchoice
  have hswap (z : I → A) (hz : F z) := hw.2.2.2.2.2 _ _ _ _ (ht.trans_le (hab z hz)).ne'
  refine ⟨F, a, b, B.selected_mass hp hw hs hC hb hN hl hβ.le ht.le hbudget,
    fun z hz => ⟨hz.1, hswap z hz⟩, ?_⟩
  apply (B.replace F a b).certify hU hfull
    (B.replace_sound hs (fun z hz => (hswap z hz).1))
    (B.replace_bound hp hw hs hb hC ht hD hab)
  intro z hz
  rw [B.replace_share _ _ _ hz]
  exact hDβ.trans (mul_le_mul_of_nonneg_left hz.2.2 hD₀)

end Batch
end LogRank.Fusion
