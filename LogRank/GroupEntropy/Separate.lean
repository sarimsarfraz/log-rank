module

public import LogRank.GroupEntropy.Penalty
public import LogRank.GroupEntropy.Restriction

/-!
# Separating noisy factors by restricting labels

When the noisy output laws of x and y have high affinity and distinct
tags, adding x,y to the kernel intersection lowers tag entropy. At an
overlap, either an input is bad or its finer tag differs from the other
one at a common coarser tag. Charge each source the failure bit and the
change in log fiber mass. This gives the entropy drop directly.
-/

@[expose] public section
noncomputable section

namespace LogRank.GroupEntropy.Restrictions

open Entropy Entropy.Law Finset Real
open scoped Classical

variable {A T : Type} [Fintype A] [Fusion A] (R : Restrictions A T) (w : Law A)

def fiber (B : Finset A) (a : A) : ℝ :=
  w.E fun b => if R.tag B b = R.tag B a then 1 else 0

def tagH (B : Finset A) : ℝ := -w.E fun a => log (R.fiber w B a)

theorem fiber_lower (B : Finset A) (a : A) : w a ≤ R.fiber w B a := by
  rw [← w.E_indicator a]
  refine w.E_mono fun b _ => ?_
  by_cases h : b = a
  · simp [h]
  rw [ite_eq_right h]
  split <;> simp

theorem fiber_upper (B : Finset A) (a : A) : R.fiber w B a ≤ 1 :=
  w.E_le_of_forall_le fun b _ => by split <;> simp

theorem tagH_nonneg (B : Finset A) : 0 ≤ R.tagH w B := by
  apply neg_nonneg.mpr
  exact w.E_le_of_forall_le fun a ha =>
    log_nonpos (ha.trans_le (R.fiber_lower w B a)).le (R.fiber_upper w B a)

theorem tagH_le (B : Finset A) : R.tagH w B ≤ w.H := by
  apply neg_le_neg
  exact w.E_mono fun a ha => log_le_log ha (R.fiber_lower w B a)

variable {B D : Finset A}

theorem fiber_mono (hs : B ⊆ D) (a : A) : R.fiber w B a ≤ R.fiber w D a := by
  refine w.E_mono fun b _ => ?_
  split
  next h => rw [ite_eq_left (R.coarsen hs h)]
  split <;> simp

theorem fiber_disjoint (hs : B ⊆ D) {a b : A}
    (hh : R.tag D a = R.tag D b) (hne : R.tag B a ≠ R.tag B b) :
    R.fiber w B a + R.fiber w B b ≤ R.fiber w D a := by
  unfold fiber
  rw [← E_add]
  refine w.E_mono fun c _ => ?_
  by_cases ha : R.tag B c = R.tag B a
  · have hb : R.tag B c ≠ R.tag B b := fun h => hne (ha.symm.trans h)
    rw [ite_eq_left ha,ite_eq_right hb,ite_eq_left (R.coarsen hs ha),add_zero]
  rw [ite_eq_right ha,zero_add]
  split
  next hb => rw [ite_eq_left ((R.coarsen hs hb).trans hh.symm)]
  split <;> simp

theorem log_gain (hs : B ⊆ D) {a b : A}
    (hh : R.tag D a = R.tag D b) (hne : R.tag B a ≠ R.tag B b)
    (ha : 0 < w a) (hb : 0 < w b) :
    1 ≤ (log (R.fiber w D a) - log (R.fiber w B a)) +
        (log (R.fiber w D b) - log (R.fiber w B b)) := by
  have ha' := ha.trans_le (R.fiber_lower w B a)
  have hb' := hb.trans_le (R.fiber_lower w B b)
  have hd := ha.trans_le (R.fiber_lower w D a)
  have he : R.fiber w D b = R.fiber w D a := by simp only [fiber,hh]
  have h₁ := log_le_sub_one_of_pos (div_pos ha' hd)
  have h₂ := log_le_sub_one_of_pos (div_pos hb' hd)
  rw [log_div ha'.ne' hd.ne'] at h₁
  rw [log_div hb'.ne' hd.ne'] at h₂
  have hsum := (div_le_one hd).mpr (R.fiber_disjoint w hs hh hne)
  rw [add_div] at hsum
  rw [he]
  linarith

theorem pair_cost (B : Finset A) (x y : A) (hne : R.tag B x ≠ R.tag B y) :
    let D := insert x (insert y B)
    aff (atom x * w) (atom y * w) ^ 2 ≤
      4 * (fail w (R.good D) + (R.tagH w B - R.tagH w D)) := by
  intro D
  have hs : B ⊆ D := subset_trans (subset_insert _ _) (subset_insert _ _)
  let g := fun a => log (R.fiber w D a) - log (R.fiber w B a)
  let c := fun a => (if R.good D a then (0:ℝ) else 1) + g a
  have hg (a : A) (ha : 0 < w a) : 0 ≤ g a :=
    sub_nonneg.mpr (log_le_log (ha.trans_le (R.fiber_lower w B a)) (R.fiber_mono w hs a))
  have hc (a : A) (ha : 0 < w a) : 0 ≤ c a :=
    add_nonneg (by split <;> simp) (hg a ha)
  have h (a b z : A) (ha : 0 < w a) (hb : 0 < w b)
      (ha' : 0 < Fusion.kernel x a z) (hb' : 0 < Fusion.kernel y b z) :
      1 ≤ c a + c b := by
    by_cases hga : R.good D a
    · by_cases hgb : R.good D b
      · obtain ⟨h₁,h₂⟩ := R.recover B x y a b z hga hgb ha' hb'
        dsimp only [c]
        rw [ite_eq_left hga,ite_eq_left hgb,zero_add,zero_add]
        exact R.log_gain w hs h₁ (hne ∘ h₂) ha hb
      refine le_add_of_nonneg_of_le (hc a ha) ?_
      dsimp only [c]
      rw [ite_eq_right hgb]
      exact le_add_of_nonneg_right (hg b hb)
    refine le_add_of_le_of_nonneg ?_ (hc b hb)
    dsimp only [c]
    rw [ite_eq_right hga]
    exact le_add_of_nonneg_right (hg a ha)
  rw [atom_mul,atom_mul]
  refine (cost_aff w _ _ c hc h).trans_eq ?_
  simp only [c,g,E_add,E_sub,tagH,fail]
  ring

variable {R} {p : Law A} {S : Finset A} {K η δ : ℝ}

/-- The greedy argument as a finite minimization. Each pair added consumes
two units of the kernel budget and drops entropy by at least δ²/8. -/
theorem NoFold.separate (hnf : R.NoFold p S K η) (hη : 0 ≤ η)
    (hs : ∀ x, 0 < p x → x ∈ S) (t : ℕ)
    (hδ : 0 < δ) (hsmall : 8 * (t : ℝ) * η ≤ δ^2)
    (hroom : 16 * (p^t).H / δ^2 + 2 + t ≤ K) :
    ∃ F ⊆ S, (∀ x ∈ F, ∀ y ∈ F, x ≠ y → aff (atom x * p^t) (atom y * p^t) ≤ δ) ∧
      (∑ x ∈ S \ F, p x) ≤ η := by
  let u := p^t
  let C := S.powerset.filter (fun B => (B.card : ℝ) * δ^2 ≤ 16 * (u.H - R.tagH u B))
  have hstart : ∅ ∈ C := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (empty_subset S),?_⟩
    rw [card_empty,Nat.cast_zero,zero_mul]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (R.tagH_le u _))
  obtain ⟨B,hB,hmin⟩ := exists_min_image C (R.tagH u) ⟨_,hstart⟩
  obtain ⟨hB',hcost⟩ := mem_filter.mp hB
  have hBS := mem_powerset.mp hB'
  have hsize : (B.card : ℝ) ≤ 16 * u.H / δ^2 := by
    rw [le_div_iff₀ (pow_pos hδ 2)]
    linarith [R.tagH_nonneg u B]
  have hK : (B.card : ℝ) + 2 + t ≤ K :=
    (add_le_add_left (add_le_add_left hsize _) _).trans hroom
  obtain ⟨F,hFS,_,hFinj,hF⟩ := hnf B hBS (by linarith [Nat.cast_nonneg (α := ℝ) t])
  refine ⟨F,hFS,?_,hF⟩
  intro x hx y hy hxy
  let D := insert x (insert y B)
  have hDS : D ⊆ S := insert_subset (hFS hx) (insert_subset (hFS hy) hBS)
  have hDB : (D.card : ℝ) ≤ B.card + 2 := by
    have h₁ := card_insert_le x (insert y B)
    have h₂ := card_insert_le y B
    exact_mod_cast (show D.card ≤ B.card + 2 by dsimp [D]; omega)
  have hfail : fail u (R.good D) ≤ t * η :=
    hnf.pow_fail hη hs t D hDS (by linarith)
  have hne : R.tag B x ≠ R.tag B y := fun he => hxy (hFinj hx hy he)
  have hpair : aff (atom x * u) (atom y * u) ^ 2 ≤
      4 * (fail u (R.good D) + (R.tagH u B - R.tagH u D)) :=
    R.pair_cost u B x y hne
  by_contra! ha
  have ha' : δ^2 < aff (atom x * u) (atom y * u) ^ 2 :=
    pow_lt_pow_left₀ ha hδ.le (by norm_num)
  have hdrop : δ^2 < 8 * (R.tagH u B - R.tagH u D) := by
    linarith only [ha',hpair,hfail,hsmall]
  have hDC : D ∈ C := by
    refine mem_filter.mpr ⟨mem_powerset.mpr hDS,?_⟩
    linarith only [hcost,hdrop,mul_le_mul_of_nonneg_right hDB (sq_nonneg δ)]
  linarith only [hmin D hDC,hdrop,sq_nonneg δ]

end LogRank.GroupEntropy.Restrictions
