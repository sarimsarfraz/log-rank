module
public import LogRank.Matching.Basic

/-! Movement inside the active face of the fractional matching constraints. -/
@[expose] public section
noncomputable section
namespace LogRank.Matching
open Finset Module
open scoped Classical

variable {V E X Y I : Type}

variable [Fintype E] {G : Network V E} {M R : Finset E} {S T : Finset V} {x y : E → ℝ}

abbrev Test (V E : Type) := E ⊕ {S : Finset V // Odd S.card}

def slack (G : Network V E) (x : E → ℝ) : Test V E → ℝ
  | .inl e => x e
  | .inr S => (∑ e ∈ cut G S.val, x e) - 1

def changeAt (G : Network V E) (z : E → ℝ) : Test V E → ℝ
  | .inl e => z e
  | .inr S => ∑ e ∈ cut G S.val, z e

def Tangent (G : Network V E) (x z : E → ℝ) :=
  (∀ v, ∑ e ∈ incident G v, z e = 0) ∧
  ∀ i, slack G x i = 0 → changeAt G z i = 0

def Respects (G : Network V E) (x y : E → ℝ) :=
  ∀ i, slack G x i = 0 → slack G y i = 0

lemma Respects.trans {z : E → ℝ} (h : Respects G x y) (g : Respects G y z) :
    Respects G x z := fun i hi => g i (h i hi)

lemma Admissible.slack_nonneg (h : Admissible G x) (i : Test V E) : 0 ≤ slack G x i := by
  cases i with
  | inl e => exact h.nonneg e
  | inr S => exact sub_nonneg.mpr (h.odd S.val S.property)

lemma of_slack (hd : ∀ v, ∑ e ∈ incident G v, x e = 1)
    (h : ∀ i, 0 ≤ slack G x i) : Admissible G x :=
  ⟨fun e => h (.inl e),hd,fun S hs => sub_nonneg.mp (h (.inr ⟨S,hs⟩))⟩

lemma slack_move (G : Network V E) (x z : E → ℝ) (t : ℝ) (i : Test V E) :
    slack G (x + t • z) i = slack G x i + t * changeAt G z i := by
  cases i with
  | inl e => rfl
  | inr S =>
    simp only [slack,changeAt,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,mul_sum]
    ring

lemma tangent (hx : Admissible G x) (hy : Admissible G y) (h : Respects G x y) :
    Tangent G x (x-y) := by
  constructor
  · intro v
    simp [sum_sub_distrib,hx.degree,hy.degree]
  intro i hi
  have hh := h i hi
  cases i with
  | inl e => exact sub_eq_zero.mpr (hi.trans hh.symm)
  | inr S =>
    simp only [slack,sub_eq_zero] at hi hh
    simp [changeAt,sum_sub_distrib,hi,hh]

lemma stays {z : E → ℝ} (h : Tangent G x z) (t : ℝ) : Respects G x (x + t • z) := by
  intro i hi
  rw [slack_move,hi,h.2 i hi,mul_zero,add_zero]

lemma feasible {z : E → ℝ} (hx : Admissible G x) (hz : Tangent G x z) (t : ℝ)
    (h : ∀ i, 0 ≤ slack G x i + t * changeAt G z i) : Admissible G (x+t • z) := by
  apply of_slack
  · intro v
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum,
      hx.degree,hz.1,mul_zero,add_zero]
  exact fun i => by rw [slack_move]; exact h i

variable [Fintype V]

theorem first_hit {z : E → ℝ} (hx : Admissible G x) (hz : Tangent G x z)
    (hn : ∃ i, changeAt G z i < 0) :
    ∃ t : ℝ, 0 < t ∧ Admissible G (x + t • z) ∧
      ∃ i, 0 < slack G x i ∧ slack G (x + t • z) i = 0 := by
  let A := univ.filter fun i => changeAt G z i < 0
  let ratio (i : Test V E) := slack G x i / (-changeAt G z i)
  have ha : A.Nonempty := by
    obtain ⟨i,hi⟩ := hn
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨i,hi,hmin⟩ := exists_min_image A ratio ha
  have hd := (mem_filter.mp hi).2
  have hs : 0 < slack G x i := (hx.slack_nonneg i).lt_of_ne
    (fun he => hd.ne (hz.2 i he.symm))
  have ht : 0 < ratio i := div_pos hs (neg_pos.mpr hd)
  refine ⟨ratio i,ht,feasible hx hz _ ?_,i,hs,?_⟩
  · intro j
    by_cases hj : changeAt G z j < 0
    · have hm := (le_div_iff₀ (neg_pos.mpr hj)).mp (hmin j (mem_filter.mpr ⟨mem_univ _,hj⟩))
      linarith
    exact add_nonneg (hx.slack_nonneg j) (mul_nonneg ht.le (le_of_not_gt hj))
  rw [slack_move]
  have he : ratio i * (-changeAt G z i) = slack G x i :=
    div_mul_cancel₀ _ (neg_ne_zero.mpr hd.ne)
  linarith

theorem perturb {z : E → ℝ} (hx : Admissible G x) (hz : Tangent G x z) :
    ∃ t : ℝ, 0 < t ∧ Admissible G (x + t • z) := by
  by_cases hn : ∃ i, changeAt G z i < 0
  · obtain ⟨t,ht,h,_⟩ := first_hit hx hz hn
    exact ⟨t,ht,h⟩
  push Not at hn
  exact ⟨1,one_pos,feasible hx hz _ fun i =>
    add_nonneg (hx.slack_nonneg i) (mul_nonneg zero_le_one (hn i))⟩

theorem move (hx : Admissible G x) (hy : Admissible G y)
    (he : ∀ e, x e = 0 → y e = 0)
    (hc : ∀ S : Finset V, Odd S.card → (∑ e ∈ cut G S, x e) = 1 → (∑ e ∈ cut G S, y e) = 1) :
    ∃ t : ℝ, 0 < t ∧ Admissible G (x + t • (x-y)) := by
  apply perturb hx (tangent hx hy ?_)
  rintro (e|⟨S,hs⟩) hi
  · exact he e hi
  exact sub_eq_zero.mpr (hc _ hs (sub_eq_zero.mp hi))

end LogRank.Matching
