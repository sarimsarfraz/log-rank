module
public import LogRank.GroupFourier.Images
public import LogRank.GroupFourier.Counterexample
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Exact descent lengths converted to subpower cost. -/
@[expose] public section
noncomputable section
open scoped Classical
open Finset Real
namespace LogRank.GroupBranch

open GroupEntropy GroupEntropy.Table

variable {G A : Type} [Group G] [Fintype G] [Fintype A]

private lemma collect_cost {C B K t : ℝ} (hc : 1 ≤ C) (hb : 1 ≤ B) (hk : 1 ≤ K)
    (ht : 0 ≤ t) {x y : ℝ} (hx : x ≤ t) (hy : y ≤ t) :
    6 * (K * B)^2 * x + B * (C * y + 1) + 1 ≤
      (K * B)^2 * ((6 + C) * t + 2) := by
  have hc' := zero_le_one.trans hc
  have hb' := zero_le_one.trans hb
  have hp : B ≤ (K * B)^2 :=
    (le_mul_of_one_le_left hb' hk).trans (le_self_pow₀
      (one_le_mul_of_one_le_of_one_le hk hb) (by decide))
  have h₁ := mul_le_mul_of_nonneg_left hx (sq_nonneg (K * B))
  have h₂ := mul_le_mul_of_nonneg_left hy (mul_nonneg hb' hc')
  have h₃ := mul_le_mul_of_nonneg_right hp (mul_nonneg hc' ht)
  linarith only [h₁,h₂,h₃,hp,hb]

private lemma absorb {C B r η : ℝ} (hc : 1 ≤ C) (hb : 1 ≤ B) (hr : 1 ≤ r) (hη : 0 < η) :
    let K := (3 * r)^η
    6 * (K * B)^2 * log (3*r) + B * (C * log (r+1) + 1) + 1 ≤
      (((6 + C) / η + 2) * (3:ℝ)^(η*3)) * B^2 * r^(η*3) := by
  intro K
  have hr' := zero_lt_one.trans_le hr
  have hk : 1 ≤ K := Real.one_le_rpow (by linarith) hη.le
  have hp := zero_lt_one.trans_le hk
  have hx : log (3*r) ≤ K / η := log_le_rpow_div (by positivity) hη
  have hy := (log_le_log (by positivity : 0 < r + 1) (by linarith : r + 1 ≤ 3*r)).trans hx
  refine (collect_cost hc hb hk (by positivity) hx hy).trans ?_
  have he : K^3 = (3:ℝ)^(η*3) * r^(η*3) := by
    unfold K
    rw [← Real.mul_rpow (by norm_num) hr'.le]
    simpa using (Real.rpow_mul_natCast (show 0 ≤ 3*r by positivity) η 3).symm
  calc
    _ ≤ (K * B)^2 * ((6 + C) * (K / η) + 2 * K) := by
      gcongr
      linarith
    _ = ((6 + C) / η + 2) * B^2 * K^3 := by ring
    _ = _ := by rw [he]; ring

theorem cheap (hi : GroupInverse) : CheapCosets Controlled := by
  intro ε hε
  let η := ε / 3
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨d, hd⟩ := exists_nat_gt (1 / η)
  have hd1 : 1 ≤ d := Nat.cast_pos.mp ((by positivity : (0:ℝ) < 1 / η).trans hd)
  obtain ⟨C,hc,hinv⟩ := hi d hd1
  have hc' := zero_lt_one.trans_le hc
  refine ⟨((6 + C) / η + 2) * (3:ℝ)^ε, by positivity, ?_⟩
  rintro B hb G _ _ f ⟨A,_,P,hP⟩
  let r := (productMatrix f).rank
  let K := (3 * (r:ℝ)) ^ η
  have hr : 1 ≤ (r:ℝ) := Nat.one_le_cast.mpr (Products.rank_pos f)
  have h3 : 1 ≤ 3 * (r:ℝ) := by linarith
  have hk : 1 ≤ K := Real.one_le_rpow h3 hη.le
  have hd' : 1 ≤ η * d := by linarith [(div_lt_iff₀ hη).mp hd]
  have hrd : (r:ℝ) ≤ K ^ d := by
    unfold K
    rw [← Real.rpow_mul_natCast (by positivity)]
    exact le_trans (b := (3 * (r:ℝ)) ^ (1:ℝ)) (by rw [Real.rpow_one]; linarith)
      (Real.rpow_le_rpow_of_exponent_le h3 hd')
  have ht : Threshold r K B C := by
    intro G' A' _ _ _ Q F hR
    exact hinv K B hk (zero_le_one.trans hb) G' A' Q F
      ((Nat.cast_le.mpr ((Q.degree_le_real_rank F).trans hR)).trans hrd)
  obtain ⟨g,H,hg,hH⟩ := descent P f hb hk hc ht hP
  refine ⟨g,H,hg,(ceil_bits Subgroup.index_pos).trans ((add_le_add hH le_rfl).trans ?_)⟩
  have hh := absorb hc hb hr hη
  rw [show η * 3 = ε by unfold η; ring] at hh
  exact hh

end LogRank.GroupBranch
