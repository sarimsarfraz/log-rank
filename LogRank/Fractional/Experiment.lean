module
public import LogRank.Fractional.Rectangles
public import LogRank.Stretched.Events

/-!
# Two independent samples

The parameter n used to test a column can depend on its marginal
coverage probability p. Running the tests at all lengths through Q lets
one pay the same lower bound for every column.
-/
@[expose] public section
noncomputable section
namespace LogRank.Fractional
open Finset Entropy Entropy.Law Stretched
open scoped Classical

structure Parameters (δ : ℝ) (r t Q : ℕ) (η : ℝ) : Prop where
  pos : 0 < δ
  le : δ ≤ 1
  threshold : 0 < η
  total : ((Q:ℝ)+1) * (r * (Q:ℝ) * (1-δ)^t) ≤ η / 2
  lengths : ∀ p : ℝ, δ ≤ p → p ≤ 1 → ∃ n ≤ Q,
    2 * η ≤ p^n ∧ ((r:ℝ) * t + 1) * (1-δ/p)^n ≤ 1/2

variable {Ω : Type} [Fintype Ω] (μ : Law Ω)

lemma prob_all (n : ℕ) (P : Ω → Prop) :
    (μ.samples (Fin n)).prob (fun v => ∀ j, P (v j)) = (μ.prob P)^n := by
  have h : (μ.prob P)^n = ∏ _ : Fin n, ∑ w : Ω, if P w then μ w else 0 := by
    simp [prob]
  rw [prob,h,Fintype.prod_sum]
  refine sum_congr rfl fun v _ => ?_
  by_cases hp : ∀ j, P (v j)
  · simp [hp,samples_apply]
  rw [ite_eq_right hp]
  obtain ⟨i,hi⟩ := not_forall.mp hp
  exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm

lemma prob_exclude (P Q : Ω → Prop) :
    μ.prob (fun w => Q w ∧ ¬ P w) = μ.prob Q - μ.prob (fun w => P w ∧ Q w) := by
  rw [prob_E,prob_E,prob_E,← E_sub]
  exact μ.E_congr fun w _ => by by_cases hp : P w <;> by_cases hq : Q w <;> simp [hp,hq]

lemma swap_prob {Ω' : Type} [Fintype Ω'] (ν : Law Ω') (P : Ω → Ω' → Prop) :
    μ.E (fun u => ν.prob (P u)) = ν.E (fun v => μ.prob (fun u => P u v)) := by
  simp_rw [prob_E]
  exact E_comm μ ν (fun u v => @ite ℝ (P u v) (Classical.propDecidable _) 1 0)

namespace Rectangles
variable {X Y : Type} {K : Type*} [Field K] (D : Rectangles Ω X Y)
  (M : Matrix X Y K) {δ η : ℝ} {r t Q n : ℕ}

def Covers (δ : ℝ) : Prop :=
  ∀ x y, δ ≤ μ.prob (fun w => x ∈ D.left w ∧ y ∈ D.right w)

lemma miss_entry (h : D.Covers μ δ) (t : ℕ) (x : X) (y : Y) :
    (μ.samples (Fin t)).prob (fun u => y ∉ D.observed u (D.pattern u x)) ≤ (1-δ)^t := by
  let P := fun w => x ∈ D.left w ∧ y ∈ D.right w
  refine le_trans ?_ ((prob_all μ t (fun w => ¬ P w)).le.trans ?_)
  · exact (μ.samples _).prob_mono fun u hu i hi =>
      hu ((D.mem_observed u x y).mpr ⟨i,hi⟩)
  rw [prob_not]
  exact pow_le_pow_left₀ (sub_nonneg.mpr (μ.prob_le_one _)) (sub_le_sub_left (h x y) _) _

variable [Fintype Y]

def miss (u : Fin t → Ω) (x : X) (v : Fin n → Ω) : Prop :=
  ¬ D.test M v ⊆ D.observed u (D.pattern u x)

lemma miss_test (hp : Parameters δ r t Q η) (h : D.Covers μ δ) (hr : D.Bounded M r)
    (x : X) (hn : n ≤ Q) (v : Fin n → Ω) :
    (μ.samples (Fin t)).prob (fun u => D.miss M u x v) ≤ r * (Q:ℝ) * (1-δ)^t := by
  refine le_trans ?_ ((prob_union_le (μ.samples (Fin t)) (D.test M v)
    (fun y u => y ∉ D.observed u (D.pattern u x)) (fun y _ => D.miss_entry μ h t x y)).trans ?_)
  · exact (μ.samples _).prob_mono fun _ h => not_subset.mp h
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (sub_nonneg.mpr hp.le) _)
  exact_mod_cast (D.test_card M hr v).trans (Nat.mul_le_mul_left _ hn)

lemma error_sum (hp : Parameters δ r t Q η) (h : D.Covers μ δ) (hr : D.Bounded M r)
    (x : X) :
    (μ.samples (Fin t)).E (fun u =>
      ∑ n ∈ range (Q+1), (μ.samples (Fin n)).prob (D.miss M u x)) ≤ η/2 := by
  refine le_trans ?_ hp.total
  rw [E_sum_finset]
  have he (n : ℕ) (hn : n ∈ range (Q+1)) :
      (μ.samples (Fin t)).E (fun u => (μ.samples (Fin n)).prob (D.miss M u x)) ≤
        r * (Q:ℝ) * (1-δ)^t := by
    rw [swap_prob (μ.samples _) (μ.samples _) (fun u v => D.miss M u x v)]
    exact (μ.samples _).E_le_of_forall_le fun v _ =>
      D.miss_test μ M hp h hr x (Nat.le_of_lt_succ (mem_range.mp hn)) v
  simpa only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] using sum_le_sum he

end Rectangles
end LogRank.Fractional
