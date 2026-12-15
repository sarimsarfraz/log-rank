module

public import LogRank.GroupClosure.Subgroups
public import LogRank.GroupClosure.Dependence

/-!
# Pruning rare labels, pairs, and decoding failures

All pruning statements pass to a positive visible event. Predicates
depending on both labels use the four-cycle estimate only when the
two coordinate sets are disjoint.
-/

@[expose] public section
noncomputable section

namespace LogRank.GroupClosure

open Filter Finset Parent Fusion
open scoped Classical

variable {X : Model} {I : Type} [Fintype I] [DecidableEq I]
  {E F : Event X I} {g h a b : Label X I} {J K : Finset I} {H : Region X}

lemma eventually_tiny (X : Model) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in U, c * (X.atIndex i).K⁻¹ < ε := by
  filter_upwards [eventually_large_K X (c/ε)] with i hi
  rw [← div_eq_mul_inv,div_lt_iff₀ (X.atIndex i).K_pos]
  exact (div_lt_iff₀' hε).mp hi

lemma Valid.prune (hg : Valid E g) (he : Large E) (R : ∀ i, Finset (X.A i))
    (hr : ∀ᶠ i in U, avg (X.p i) (fun a => mark (a ∉ R i)) ≤ (X.atIndex i).K⁻¹) :
    ∃ F, Large F ∧ Refines F E ∧ ∀ᶠ i in U, ∀ x, F i x → g i x ∈ R i := by
  rcases he.either (fun i x => g i x ∈ R i) with h|h
  · exact ⟨_,h,Eventually.of_forall fun _ _ hx => hx.1,Eventually.of_forall fun _ _ hx => hx.2⟩
  obtain ⟨c,hc,_,hm⟩ := h
  obtain ⟨m,C,hC,hg⟩ := hg
  obtain ⟨i,hi,hi',hi'',hbad⟩ := (hm.and (hg.and (hr.and (eventually_tiny X (C^2) hc)))).exists
  have hh := certified_avg (X.atIndex i).law hC hi' (fun a => mark (a ∉ R i))
    (fun _ => mark_nonneg _)
  rw [mass_avg] at hi
  simp only [mark_and] at hi
  exact ((hi.trans (hh.trans (mul_le_mul_of_nonneg_left hi'' (sq_nonneg C)))).not_gt hbad).elim

lemma Valid.full (hg : Valid E g) (he : Large E) (hH : Admissible H) :
    ∃ F, Large F ∧ Refines F E ∧
      ∀ᶠ i in U, ∀ x, F i x → ((X.P i).rep (g i x)).Full (H i) := by
  obtain ⟨R,hR,hr⟩ := hH.representatives
  obtain ⟨F,hF,hf,hg⟩ := hg.prune he R hr
  exact ⟨F,hF,hf,(hR.and hg).mono fun _ hi x hx => hi.1.2.1 _ (hi.2 x hx)⟩

lemma Valid.equal (hg : Valid E g) (hh : Valid E h) (he : Large E) (hH : Admissible H)
    (heq : ∀ᶠ i in U, ∀ x, E i x → ∀ s ∈ H i, X.theta i (g i x) s = X.theta i (h i x) s) :
    ∃ F, Large F ∧ Refines F E ∧ Agrees F g h := by
  obtain ⟨R,hR,hr⟩ := hH.representatives
  obtain ⟨F,hF,hf,h₁⟩ := hg.prune he R hr
  obtain ⟨D,hD,hd,h₂⟩ := (hh.shrink hf).prune hF R hr
  refine ⟨D,hD,hd.trans hf,?_⟩
  filter_upwards [hR,h₁,h₂,hd,hf,heq] with i hR h₁ h₂ hd hf heq x hx
  have ha := h₁ x (hd x hx)
  have hb := h₂ x hx
  have hga := hR.2.1 _ ha
  have hgb := hR.2.1 _ hb
  exact hR.2.2 _ ha _ hb (((X.P i).full_equivalent hga hgb).mpr
    ((X.P i).full_theta_eq hga hgb (heq x (hf x (hd x hx)))))

lemma Admissible.pair_rare (hH : Admissible H) :
    RarePair (X := X) (fun i a b => ¬(X.P i).PairFull (H i) a b) := by
  intro ε hε
  filter_upwards [hH.room,eventually_tiny X 2 hε] with i hi ht
  let s := X.atIndex i
  have h := s.P.pair_fail s.images s.flat s.law (fun a => (s.supp a).mpr)
    s.hB s.K_pos.le hi
  refine lt_of_le_of_lt ?_ (h.trans_lt ht)
  simp only [avg,mul_sum]
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  by_cases hh : (X.P i).PairFull (H i) a b <;> simp [mark,hh,s]

lemma Valid.independent (hg : Valid E g) (hh : Valid E h)
    (hJ : OnCoords g J) (hK : OnCoords h K) (hd : Disjoint J K) (he : Large E)
    (hH : Admissible H) :
    ∃ F, Large F ∧ Refines F E ∧
      ∀ᶠ i in U, ∀ x, F i x → (X.P i).PairFull (H i) (g i x) (h i x) := by
  obtain ⟨F,hF,hf,h⟩ := hg.avoid_pair hh hJ hK hd hH.pair_rare he
  exact ⟨F,hF,hf,h.mono fun _ hi x hx => not_not.mp (hi x hx)⟩

theorem decoder (X : Model) :
    ∃ f : ∀ i, X.A i → Additive (X.G i → ℂ) → X.A i,
    RarePair (X := X) (fun i a b => f i b (X.key i a + X.key i b) ≠ a) := by
  have h (i : ℕ) : ∃ f : X.A i → Additive (X.G i → ℂ) → X.A i, ∀ b ∈ (X.atIndex i).S,
      (∑ a, if f b (X.key i a + X.key i b) = a then 0 else X.p i a) ≤ (X.atIndex i).K⁻¹ := by
    let s := X.atIndex i
    exact s.P.pair_decoder s.images s.flat s.law (fun a => (s.supp a).mpr) s.hB s.one_le
  choose f hf using h
  refine ⟨f,fun ε hε => ?_⟩
  filter_upwards [eventually_tiny X 1 hε] with i hi
  rw [avg_comm]
  rw [one_mul] at hi
  let s := X.atIndex i
  let p : Entropy.Law (X.A i) := ⟨s.p,s.law.1,s.law.2⟩
  refine lt_of_le_of_lt ?_ hi
  refine p.E_le_of_forall_le fun b hb => ?_
  refine le_trans ?_ (hf i b ((s.supp b).mpr hb.ne'))
  refine sum_le_sum fun a _ => ?_
  by_cases he : f i b (X.key i a + X.key i b) = a <;> simp [mark,he]

end LogRank.GroupClosure
