module
public import LogRank.MarkedRows.Clip

/-!
# A randomized event with flat conditional atoms

Make one conditional coin toss at each sample. The projection to the
original sample is unchanged, so all unconditioned hypotheses can be
used on the enlarged space. The event of retaining the sample realizes
the clipped masses exactly.
-/
@[expose] public section
noncomputable section
namespace LogRank.MarkedRows.Thin
open Entropy Entropy.Law Heat Finset Real
open Stretched (prob_cond_mul)
open scoped Classical

variable {Ω B A : Type} [Fintype Ω] [Fintype B] [Fintype A]

def coin (p : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) : Law Bool where
  mass b := if b then p else 1-p
  nn b := by split <;> linarith
  total := by simp

variable (μ : Law Ω) (E : Ω → Prop) (F : Ω → B) (Z : Ω → A)

def cell (z : B) (a : A) : ℝ := μ.prob fun x => E x ∧ F x = z ∧ Z x = a

omit [Fintype B] in
lemma mass (z : B) : (∑ a, cell μ E F Z z a) = μ.prob (fun x => E x ∧ F x = z) := by
  simp only [cell,prob]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp only [← and_assoc]
  by_cases h : E x ∧ F x = z <;> simp [h]

lemma partition (Q : B → A → Prop) :
    μ.prob (fun x => E x ∧ Q (F x) (Z x)) =
      ∑ z, ∑ a, if Q z a then cell μ E F Z z a else 0 := by
  rw [prob]
  have he (z : B) (a : A) :
      (if Q z a then cell μ E F Z z a else 0) =
      ∑ x, if F x = z then if Z x = a then if E x ∧ Q z a then μ x else 0 else 0 else 0 := by
    rw [cell,prob]
    rw [← show (∑ _x : Ω, (0:ℝ)) = 0 from sum_const_zero,← sum_ite_irrel]
    refine sum_congr rfl fun x _ => ?_
    split_ifs <;> aesop
  refine Eq.trans ?_ (sum_congr rfl fun z _ => sum_congr rfl fun a _ => (he z a).symm)
  conv_rhs =>
    arg 2
    ext
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp [sum_ite_irrel]

def retained (E : Ω → Prop) (x : Ω × Bool) : Prop := E x.1 ∧ x.2 = true

omit [Fintype B] [Fintype A] in
theorem realize (v : B → A → ℝ) (hv : ∀ z a, 0 ≤ v z a ∧ v z a ≤ cell μ E F Z z a) :
    ∃ ν : Law (Ω × Bool), ν.push Prod.fst = μ ∧
      ∀ z a, cell ν (retained E) (F ∘ Prod.fst) (Z ∘ Prod.fst) z a = v z a := by
  let p z a := v z a / cell μ E F Z z a
  have hp z a : 0 ≤ p z a := div_nonneg (hv z a).1 (μ.prob_nn _)
  have hvp z a : cell μ E F Z z a * p z a = v z a := by
    rcases (μ.prob_nn (fun x => E x ∧ F x = z ∧ Z x = a)).eq_or_lt with h|h
    · have hh := hv z a
      change 0 = cell μ E F Z z a at h
      rw [← h,zero_mul]
      exact le_antisymm hh.1 (hh.2.trans h.ge)
    exact mul_div_cancel₀ _ h.ne'
  have hq z a : p z a ≤ 1 := by
    rcases (μ.prob_nn (fun x => E x ∧ F x = z ∧ Z x = a)).eq_or_lt with h|h
    · change 0 = cell μ E F Z z a at h
      simp [p,← h]
    exact (div_le_one h).mpr (hv z a).2
  let K (x : Ω) := coin (p (F x) (Z x)) (hp _ _) (hq _ _)
  refine ⟨μ.joint K,?_,fun z a => ?_⟩
  · apply ext_E
    intro f
    rw [E_push,E_joint]
    simp
  rw [← hvp,cell,prob,Fintype.sum_prod_type,cell,prob,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  simp only [Fintype.sum_bool,retained,Function.comp_apply,joint_apply,K,coin]
  by_cases h : E x ∧ F x = z ∧ Z x = a
  · rw [h.2.1,h.2.2]
    simp [h.1]
  simp [h]

omit [Fintype B] in
lemma flat_entropy {M t : ℝ} (ht : t ≤ M) (he : 0 < μ.prob E)
    (hw : ∀ z a, exp t * cell μ E F Z z a ≤ ∑ b, cell μ E F Z z b) :
    t ≤ truncH (μ.condition E) F Z M := by
  apply Law.le_E_of_forall_le
  intro x hx
  refine le_min ?_ ht
  let ν := μ.condition E
  have hs : 0 < ν.prob (fun y => F y = F x) := fiber_pos _ _ hx
  have heq (a : A) : cell μ E F Z (F x) a =
      μ.prob E * (ν.prob (fun y => F y = F x) * (posterior ν F x).push Z a) := by
    rw [push_eq_prob,posterior,prob_cond_mul]
    exact (prob_cond_mul μ E (fun y => F y = F x ∧ Z y = a)).symm
  have hh := hw (F x) (Z x)
  rw [mass,heq,← prob_cond_mul] at hh
  have hq : exp t * (posterior ν F x).push Z (Z x) ≤ 1 := by
    apply le_of_mul_le_mul_left _ (mul_pos he hs)
    rw [mul_one]
    exact (le_of_eq (by ring)).trans hh
  have hl := log_le_log (mul_pos (exp_pos t) (observation_pos ν F Z hx)) hq
  rw [log_mul (exp_pos _).ne' (observation_pos ν F Z hx).ne',log_exp,log_one] at hl
  change t ≤ -log ((posterior ν F x).push Z (Z x))
  linarith only [hl]

end LogRank.MarkedRows.Thin
