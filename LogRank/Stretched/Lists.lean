module
public import LogRank.Stretched.Events

/-!
# Recovering labels from short lists

Every element on a threshold list costs at least its threshold in
posterior mass. The arguments allow impossible fibers, including a
side-information space with no finiteness assumption.
-/
@[expose] public section
noncomputable section
namespace LogRank.Stretched
open Heat Entropy Entropy.Law Finset Real
open scoped Classical

variable {Ω B A : Type} [Fintype Ω] [Fintype A]
  (μ : Law Ω) (F : Ω → B) (Z : Ω → A) (t : ℝ)

def choices (b : B) : Finset A :=
  univ.filter fun a => exp (-t) ≤ (μ.condition (fun x => F x = b)).push Z a

theorem mem_choices (x : Ω) (a : A) :
    a ∈ choices μ F Z t (F x) ↔ exp (-t) ≤ (posterior μ F x).push Z a := by
  simp [choices,posterior]

theorem choices_card (b : B) : ((choices μ F Z t b).card : ℝ) ≤ exp t := by
  let ν := (μ.condition (fun x => F x = b)).push Z
  let s := choices μ F Z t b
  have h : (s.card : ℝ) * exp (-t) ≤ 1 := calc
    _ = ∑ _a ∈ s, exp (-t) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ a ∈ s, ν a := sum_le_sum fun _ ha => (mem_filter.mp ha).2
    _ ≤ ∑ a, ν a := sum_le_univ_sum_of_nonneg (fun a => ν.nn a)
    _ = 1 := ν.total
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos t), one_mul] at h
  exact h

theorem E_label (a : A) : μ.E (fun x => (posterior μ F x).push Z a) = μ.push Z a := by
  simp only [push_apply, E_posterior]

theorem choices_prob (a : A) :
    μ.prob (fun x => a ∈ choices μ F Z t (F x)) ≤ exp t * μ.push Z a := by
  have h := prob_markov μ (f := fun x => (posterior μ F x).push Z a)
    (fun _ => Law.nn _ _) (fun x => a ∈ choices μ F Z t (F x))
    (t := exp (-t)) (fun x _ ha => (mem_choices μ F Z t x a).mp ha)
  rw [E_label, exp_neg, inv_mul_le_iff₀ (exp_pos t)] at h
  exact h

theorem choices_miss {L : ℝ} (ht : 0 < t) (htL : t ≤ L)
    (h : truncH μ F Z L ≤ t/4) :
    μ.prob (fun x => Z x ∉ choices μ F Z t (F x)) ≤ 1/4 := by
  apply le_of_mul_le_mul_left _ ht
  rw [← mul_div_assoc, mul_one]
  refine le_trans ?_ h
  refine prob_markov μ (f := fun x => min (surprise μ F Z x) L)
    (fun x => le_min (surprise_nn μ F Z x) (ht.le.trans htL)) _ ?_
  intro x hx hm
  have hl := lt_of_not_ge (mt (mem_choices μ F Z t x (Z x)).mpr hm)
  have hs := (log_lt_iff_lt_exp (observation_pos μ F Z hx)).mpr hl
  exact le_min (by unfold surprise; linarith) htL

theorem prob_guess (g : B → A) :
    μ.prob (fun x => Z x = g (F x)) =
      μ.E fun x => (posterior μ F x).push Z (g (F x)) := by
  simp only [prob_E, push_apply]
  exact (E_fiber μ F (fun x y => if Z y = g (F x) then 1 else 0)
    (fun _ _ _ _ he => by rw [he])).symm

theorem exists_guesser {L : ℝ} (ht : 0 < t) (htL : t ≤ L)
    (h : truncH μ F Z L ≤ t/4) :
    ∃ g : B → A, 3/4 * exp (-t) ≤ μ.prob (fun x => Z x = g (F x)) := by
  obtain ⟨a,_⟩ := (μ.push Z).exists_pos
  have ha : (univ : Finset A).Nonempty := ⟨a,mem_univ a⟩
  choose g _ hg using fun b => univ.exists_max_image
    ((μ.condition (fun x => F x = b)).push Z) ha
  let P (x : Ω) := Z x ∈ choices μ F Z t (F x)
  have hp : 3/4 ≤ μ.prob P := by
    have hh : μ.prob (fun x => ¬ P x) ≤ 1/4 := choices_miss μ F Z t ht htL h
    rw [prob_not] at hh
    linarith
  refine ⟨g,?_⟩
  rw [prob_guess, mul_comm]
  apply le_trans (mul_le_mul_of_nonneg_left hp (exp_pos _).le)
  exact prob_markov μ (fun _ => Law.nn _ _) _ fun x _ hx =>
    ((mem_choices μ F Z t x (Z x)).mp hx).trans (hg (F x) (Z x) (mem_univ _))

theorem guess_bound (g : B → A) {u : ℝ} (hu : 0 ≤ u) :
    μ.prob (fun x => Z x = g (F x) ∧ (posterior μ F x).push Z (Z x) < u) ≤ u := by
  let P (x : Ω) := Z x = g (F x) ∧ (posterior μ F x).push Z (Z x) < u
  suffices μ.prob P ≤ u from this
  rw [prob_E, ← E_posterior μ F]
  refine μ.E_le_of_forall_le fun x hx => ?_
  by_cases h : (posterior μ F x).push Z (g (F x)) < u
  · apply le_trans _ h.le
    rw [push_apply]
    refine (posterior μ F x).E_mono fun y hy => ?_
    have he := ((posterior_pos_iff μ F hx y).mp hy).2
    by_cases hp : P y
    · rw [ite_eq_left hp, ite_eq_left (hp.1.trans (congrArg g he))]
    rw [ite_eq_right hp]
    split <;> simp
  apply le_trans _ hu
  refine (posterior μ F x).E_le_of_forall_le fun y hy => ?_
  have he := ((posterior_pos_iff μ F hx y).mp hy).2
  rw [ite_eq_right]
  intro hp
  apply h
  have ht := hp.2
  rw [hp.1,posterior_eq μ F he,he] at ht
  exact ht

end LogRank.Stretched
