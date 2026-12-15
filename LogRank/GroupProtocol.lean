module

public import LogRank.GroupProtocolSpec
public import LogRank.GroupProtocol.Step

/-!
# Iterating constant cosets

For each positive exponent, the ranks decrease geometrically after a
monochromatic restriction. The same exponent works for the final protocol.
-/
@[expose] public section
noncomputable section
open scoped Classical
namespace LogRank

/-- The iteration uses the same bound B at all descendants. -/
theorem group_protocol_of_cosets {P : GroupInvariant} (hP : Inherited P)
    (hcos : CheapCosets P) : GroupProtocolBound P := by
  intro ε hε
  obtain ⟨C, hC, h⟩ := hcos ε hε
  let q := (3 / 4 : ℝ) ^ ε
  have hq : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hε
  have hq₀ : 0 < q := by unfold q; positivity
  let D := max 2 (2 * C / (1 - q))
  have hD : 2 ≤ D := le_max_left _ _
  have hD₀ : 0 < D := by linarith
  have hgap : 2 * C ≤ D * (1 - q) :=
    (div_le_iff₀ (sub_pos.mpr hq)).mp (le_max_right _ _)
  refine ⟨D, hD₀, ?_⟩
  intro B hB
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  suffices main : ∀ (r : ℕ) (G : Type) [Group G] [Fintype G] (f : G → Bool),
      P B G f → (productMatrix f).rank = r →
      ∃ n : ℕ, Protocol (fun x y => f (x * y)) n ∧
        (n : ℝ) ≤ D * B ^ 2 * (r : ℝ) ^ ε from
    fun G _ _ f hf => main _ G f hf rfl
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro G _ _ f hf hr
    have hr₀ : 0 < r := (Products.rank_pos f).trans_eq hr
    by_cases he : r = 1
    · refine ⟨2, rank_one_protocol f (hr.trans he), ?_⟩
      rw [he, Nat.cast_one, Real.one_rpow, mul_one, Nat.cast_two]
      exact hD.trans (le_mul_of_one_le_right hD₀.le (one_le_pow₀ hB))
    obtain ⟨g, H, hc, hcost⟩ := h B hB G f hf
    rw [hr] at hcost
    let L := D * B ^ 2 * (r : ℝ) ^ ε * q
    have hL : 0 ≤ L := by unfold L; positivity
    refine ⟨⌊L⌋₊ + Nat.clog 2 H.index + Nat.clog 2 H.index,
      constant_coset_step f g H hc _ ?_, ?_⟩
    · intro u v hu
      let F (x : H) := f (u * x * v)
      let s := (productMatrix F).rank
      have hrel : 2 * s ≤ r + 1 := by rw [← hr]; exact hu
      have hs : s < r := by omega
      obtain ⟨n, hn, hn'⟩ := ih s hs H F (hP B hB G f hf H u v) rfl
      apply hn.mono
      apply Nat.le_floor
      refine hn'.trans ?_
      have h34 : (s : ℝ) ≤ (r : ℝ) * (3 / 4) := by
        have : 4 * (s : ℝ) ≤ 3 * (r : ℝ) := by exact_mod_cast (show 4*s ≤ 3*r by omega)
        linarith
      calc
        _ ≤ D * B ^ 2 * ((r : ℝ) * (3 / 4)) ^ ε :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h34 hε.le) (by positivity)
        _ = L := by rw [Real.mul_rpow (by positivity) (by norm_num), ← mul_assoc]
    · have hpaid := mul_le_mul_of_nonneg_right hgap
        (show 0 ≤ B ^ 2 * (r : ℝ) ^ ε by positivity)
      rw [Nat.cast_add, Nat.cast_add]
      have hfloor := Nat.floor_le hL
      unfold L at hfloor
      linarith

end LogRank
