module
public import LogRank.ScaleModel.MeanPower

/-! Taylor translation and bounds at the mean of the low inputs. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker


variable {X U H Z : Type} [Fintype X] [Fintype U] [Fintype H] [Fintype Z]
  {μ : Law X} {u : X → U → ℝ} {a b P S : ℝ} {p q i j : ℕ} {A : Coeff p U H Z}

lemma choose_bound (n i : ℕ) : (n.choose i : ℝ) ≤ 2^n := by
  exact_mod_cast Nat.choose_le_two_pow n i

lemma jet_mean_diff (hA : Op (canonical A) b)
    (hu : Bdd μ u 1) (h : Spread μ (fun x => u x - mean μ u) (a^2)) (ha : 0 ≤ a)
    (hi : i ≤ p) :
    Op ((∑ x, μ x • jet A (u x) i) - jet A (mean μ u) i) (2^p * (b*(p*a))) := by
  let B := pop (canonical A) (Nat.sub_add_cancel hi)
  have hh := ((hA.pop (Nat.sub_add_cancel hi)).shift_center hu h ha).scale
    (show 0 ≤ (p.choose i : ℝ) by positivity)
  rw [smul_sub, Finset.smul_sum] at hh
  have he : (∑ x, μ x • jet A (u x) i) =
      ∑ x, (p.choose i : ℝ) • μ x • atPower B (u x) := by
    refine sum_congr rfl fun x _ => ?_
    rw [jet_eq _ _ hi]
    exact smul_comm _ _ _
  rw [he, jet_eq _ _ hi]
  refine hh.mono ?_
  apply mul_le_mul (choose_bound _ _) _ _ (by positivity)
  · exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) ha) hA.nn
  · exact mul_nonneg hA.nn (by positivity)

lemma caps_mean (hu : Bdd μ u 1) (h : Spread μ (fun x => u x - mean μ u) (a^2))
    (ha : 0 ≤ a) (hp : 1 ≤ P) (hs : 1 ≤ S)
    (hsmall : 2^p * (P*S^p*(p*a)) ≤ 1)
    (hc : ∀ x, 0 < μ x → Caps A (u x) P S) :
    Caps A (mean μ u) (2*P) S := by
  obtain ⟨x,hx⟩ := μ.exists_pos
  intro i hi
  have hg := jet_mean_diff (hc x hx).raw hu h ha hi
  have hm := Op.average (μ := μ) (A := fun x => jet A (u x) i)
    (show 0 ≤ P*S^i by positivity) (fun x hx => hc x hx i hi)
  have hh := hm.sub (hg.mono hsmall)
  rw [sub_sub_cancel] at hh
  apply hh.mono
  have hi' := one_le_mul_of_one_le_of_one_le hp (one_le_pow₀ hs (n := i))
  linarith only [hi']

omit [Fintype Z] in
lemma jet_large (A : Coeff p U H Z) (u : U → ℝ) (hi : p < i) :
    jet A u i = 0 := dite_eq_right (not_le.mpr hi)

omit [Fintype Z] in
lemma jet_smul_arg (A : Coeff p U H Z) (u : U → ℝ) (r : ℝ) (i : ℕ) :
    jet A (r • u) i = r^(p-i) • jet A u i := by
  by_cases hi : i ≤ p
  · rw [jet_eq _ _ hi, jet_eq _ _ hi, atPower_smul, smul_comm]
  · simp only [jet_large _ _ (lt_of_not_ge hi), smul_zero]

omit [Fintype Z] in
lemma atPower_affine (A : Coeff p U H Z) (u v : U → ℝ) (r t : ℝ) :
    atPower A (r • u + t • v) =
      ∑ i ∈ range (p+1), (r^(p-i) * t^i) • atPower (jet A u i) v := by
  rw [atPower_line]
  refine sum_congr rfl fun i _ => ?_
  rw [jet_smul_arg, atPower_coef_smul, smul_smul, mul_comm]

omit [Fintype Z] in
lemma atPower_line_long (A : Coeff p U H Z) (u v : U → ℝ) (t : ℝ) (hp : p ≤ q) :
    atPower A (u + t • v) = ∑ i ∈ range (q+1), t^i • atPower (jet A u i) v := by
  rw [atPower_line]
  refine sum_subset (range_mono (Nat.succ_le_succ hp)) fun i _ hi => ?_
  simp only [mem_range,not_lt] at hi
  simp [jet_large _ _ hi, atPower, slice]

omit [Fintype Z] in
lemma canonical_sum {I : Type} (s : Finset I) (B : I → Coeff p U H Z) :
    canonical (∑ i ∈ s, B i) = ∑ i ∈ s, canonical (B i) := by
  simp only [canonical, Matrix.sum_mul]

omit [Fintype Z] in
/-- Taylor coefficients at a translated point, with all slots still symmetric. -/
lemma jet_translate (A : Coeff p U H Z) (x y : U → ℝ) (hi : i ≤ p) :
    jet A x i = ∑ j ∈ range (p+1), jet (jet A y j) (x-y) i := by
  have he (v : U → ℝ) :
      atPower (jet A x i) v =
        atPower (∑ j ∈ range (p+1), jet (jet A y j) (x-y) i) v := by
    rw [atPower_sum]
    refine jet_unique (g := fun i => ∑ j ∈ range (p+1),
      atPower (jet (jet A y j) (x-y) i) v) ?_ hi
    intro t
    have hh : x + t • v = y + ((x-y) + t • v) := by abel
    rw [hh, atPower_taylor]
    simp only [Finset.smul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j hj =>
      atPower_line_long _ _ _ _ (Nat.le_of_lt_succ (mem_range.mp hj))
  simpa only [canonical_sum, canonical_jet] using canonical_ext he

end LogRank.ScaleModel
