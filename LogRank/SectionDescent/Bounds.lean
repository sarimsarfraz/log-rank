module

public import LogRank.SectionDescent.Protocol

/-!
# Simultaneous control by rank and nonabelian simple sections
-/

@[expose] public section
noncomputable section
namespace LogRank.SectionDescent
open GroupEntropy GroupEntropy.Table GroupBranch Solvable.High Finset Real
open scoped Classical

variable {G A : Type} [Group G] [Fintype G] [Fintype A]
  {r : ℕ} {K B : ℝ}

/-- Increase the inverse scale, if necessary, until its seventh power bounds
the log orders of the simple sections. The extra cost is polynomial in B. -/
lemma exists_scale (hr : 0 < r) (hb : 1 ≤ B) :
    ∃ K : ℝ, Scale r K ∧ B ≤ K^7 ∧ K^1526 ≤ max (B^218) (twoThirdsCost r) := by
  let b := B ^ (1/7:ℝ)
  have hb₀ := zero_le_one.trans hb
  have he : b^7 = B := by
    unfold b
    rw [← rpow_mul_natCast hb₀]
    norm_num
  refine ⟨max b (TwoThirds.level r), ⟨hr,le_max_right _ _⟩, ?_, ?_⟩
  · exact he.symm.le.trans (pow_le_pow_left₀ (rpow_nonneg hb₀ _) (le_max_left _ _) _)
  rcases le_total b (TwoThirds.level r) with hl|hl
  · rw [max_eq_right hl]
    refine le_max_of_le_right ((pow_le_pow_right₀ (TwoThirds.level_one hr)
      (by decide : 1526 ≤ 5000)).trans_eq ?_)
    rw [TwoThirds.level, ← exp_nat_mul, twoThirdsCost, ← TwoThirds.root_two hr]
    congr 1
    push_cast
    ring
  · rw [max_eq_left hl, show (1526:ℕ) = 7*218 by decide, pow_mul, he]
    exact le_max_left _ _

theorem coset_of_rank (hi : Inverse) (hs : Sections.Small G B) (hb : 1 ≤ B)
    (f : G → Bool) (hr : (productMatrix f).rank ≤ r) :
    ConstantCoset f (max (B^218) (twoThirdsCost r)) := by
  obtain ⟨K,h,hb',hk⟩ := exists_scale ((Products.rank_pos f).trans_le hr) hb
  exact (h.coset hi (hs.mono hb') f hr).mono
    ((h.pow_mono (by decide : 1521 ≤ 1526)).trans hk)

theorem protocol_of_rank (hi : Inverse) (hs : Sections.Small G B) (hb : 1 ≤ B)
    (f : G → Bool) (hr : (productMatrix f).rank ≤ r) :
    ∃ n : ℕ, Protocol (fun x y => f (x*y)) n ∧ (n:ℝ) ≤ max (B^218) (twoThirdsCost r) := by
  obtain ⟨K,h,hb',hk⟩ := exists_scale ((Products.rank_pos f).trans_le hr) hb
  obtain ⟨n,hp,hc⟩ := h.protocol hi (hs.mono hb') f hr
  exact ⟨n,hp,hc.trans ((h.pow_mono (by decide : 1523 ≤ 1526)).trans hk)⟩

/-- A constant left coset for any group with bounded nonabelian simple sections. -/
theorem coset (hi : Inverse) (hs : Sections.Small G B) (hb : 1 ≤ B) (f : G → Bool) :
    ∃ (g : G) (H : Subgroup G), (∀ x : H, f (g*x) = f g) ∧
      log (H.index:ℝ) / log 2 ≤ max (B^218) (twoThirdsCost (productMatrix f).rank) :=
  coset_of_rank hi hs hb f le_rfl

/-- A deterministic protocol at the same explicit cost. -/
theorem protocol (hi : Inverse) (hs : Sections.Small G B) (hb : 1 ≤ B) (f : G → Bool) :
    ∃ n : ℕ, Protocol (fun x y => f (x*y)) n ∧
      (n:ℝ) ≤ max (B^218) (twoThirdsCost (productMatrix f).rank) :=
  protocol_of_rank hi hs hb f le_rfl

end LogRank.SectionDescent
