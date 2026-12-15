module
public import LogRank.Heat.WeakSpec

/-! Elementary event bounds for finite couplings and the loss to irregular samples. -/
@[expose] public section
noncomputable section
namespace LogRank.Stretched
open Heat Entropy Entropy.Law Finset Real
open scoped Classical

variable {Ω B : Type} [Fintype Ω] (μ : Law Ω)

theorem prob_mono_on {P Q : Ω → Prop} (h : ∀ x, 0 < μ x → P x → Q x) :
    μ.prob P ≤ μ.prob Q := by
  rw [prob_E, prob_E]
  refine μ.E_mono fun x hx => ?_
  by_cases hp : P x
  · rw [ite_eq_left hp, ite_eq_left (h x hx hp)]
  rw [ite_eq_right hp]
  split <;> simp

theorem prob_congr_on {P Q : Ω → Prop} (h : ∀ x, 0 < μ x → (P x ↔ Q x)) :
    μ.prob P = μ.prob Q := by
  exact le_antisymm (prob_mono_on μ fun x hx => (h x hx).mp)
    (prob_mono_on μ fun x hx => (h x hx).mpr)

theorem prob_or (P Q : Ω → Prop) :
    μ.prob (fun x => P x ∨ Q x) ≤ μ.prob P + μ.prob Q := by
  rw [prob_E, prob_E, prob_E, ← E_add]
  exact μ.E_mono fun x _ => by by_cases hp : P x <;> by_cases hq : Q x <;> simp [hp,hq]

theorem prob_not (P : Ω → Prop) : μ.prob (fun x => ¬ P x) = 1 - μ.prob P := by
  rw [prob_E, prob_E, ← μ.E_const 1, ← E_sub]
  exact μ.E_congr fun x _ => by by_cases h : P x <;> simp [h]

theorem prob_union (s : Finset B) (P : B → Ω → Prop) :
    μ.prob (fun x => ∃ b ∈ s, P b x) ≤ ∑ b ∈ s, μ.prob (P b) := by
  simp only [prob_E]
  rw [← E_sum_finset]
  refine μ.E_mono fun x _ => ?_
  have hn (b : B) (_ : b ∈ s) : (0:ℝ) ≤ if P b x then 1 else 0 := by split <;> simp
  split
  · next h =>
    obtain ⟨b,hb,hx⟩ := h
    simpa only [ite_eq_left hx] using single_le_sum hn hb
  exact sum_nonneg hn

theorem prob_union_le (s : Finset B) (P : B → Ω → Prop) {b : ℝ}
    (h : ∀ i ∈ s, μ.prob (P i) ≤ b) :
    μ.prob (fun x => ∃ i ∈ s, P i x) ≤ s.card * b := by
  refine (prob_union μ s P).trans ?_
  simpa only [sum_const, nsmul_eq_mul] using sum_le_sum h

theorem prob_cond_mul (P Q : Ω → Prop) :
    μ.prob P * (μ.condition P).prob Q = μ.prob (fun x => P x ∧ Q x) := by
  rcases (μ.prob_nn P).eq_or_lt with h|h
  · rw [← h, zero_mul]
    exact le_antisymm (μ.prob_nn _) ((μ.prob_mono fun _ h => h.1).trans h.ge)
  rw [prob_E (μ.condition P), E_condition _ _ h, mul_div_cancel₀ _ h.ne', prob_E]
  exact μ.E_congr fun x _ => by by_cases hx : P x <;> simp [hx]

theorem prob_push [Fintype B] (f : Ω → B) (P : B → Prop) :
    (μ.push f).prob P = μ.prob (fun x => P (f x)) := by
  rw [prob_E, prob_E, E_push]

theorem prob_markov {f : Ω → ℝ} (hf : ∀ x, 0 ≤ f x) (P : Ω → Prop) {t : ℝ}
    (h : ∀ x, 0 < μ x → P x → t ≤ f x) : t * μ.prob P ≤ μ.E f := by
  rw [prob_E, ← E_mul_left]
  refine μ.E_mono fun x hx => ?_
  split
  · next hp => rw [mul_one]; exact h x hx hp
  rw [mul_zero]; exact hf x

variable {G I : Type} [Fintype G] [Fintype I] [DecidableEq I] {η : Law G}
  {d : ℕ} {K : ℝ} {μ : Law Ω} {X Y : Ω → I → G}

theorem coord_law (hc : μ.push X = η.samples I) (i : I) :
    μ.push (fun x => X x i) = η := by
  rw [show (fun x => X x i) = (fun z => z i) ∘ X from rfl, ← push_comp, hc]
  exact ext_E fun f => by rw [E_push]; exact E_tensor_coord (fun _ => η) i f

theorem irregular_single (hk : 1 ≤ K)
    (hs : ((univ.filter fun a => 0 < η a).card : ℝ) ≤ K^d) :
    η.prob (fun a => ¬ regular η K d a) ≤ K ^ (-(d:ℝ)) := by
  let s := univ.filter fun a => 0 < η a
  have h0 : 0 < K := zero_lt_one.trans_le hk
  calc
    _ ≤ ∑ a ∈ s, K ^ (-2*(d:ℝ)) := by
      rw [prob, sum_filter]
      refine sum_le_sum fun a _ => ?_
      by_cases h : 0 < η a
      · rw [ite_eq_left h]
        split
        · next hh => exact le_of_not_ge hh
        exact (rpow_pos_of_pos h0 _).le
      have hz := le_antisymm (le_of_not_gt h) (η.nn a)
      simp [hz]
    _ ≤ K^d * K ^ (-2*(d:ℝ)) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hs (rpow_pos_of_pos h0 _).le
    _ = _ := by
      rw [← rpow_natCast, ← rpow_add h0]
      congr 1
      ring

theorem irregular_bound [AddCommGroup G] (hc : Coupling η μ X Y) (hk : 1 ≤ K)
    (hs : ((univ.filter fun a => 0 < η a).card : ℝ) ≤ K^d) :
    μ.prob (fun x => ¬ ∀ i, regular η K d (X x i) ∧ regular η K d (Y x i)) ≤
       2 * (Fintype.card I:ℝ) * K ^ (-(d:ℝ)) := by
  have h (W : Ω → I → G) (hW : μ.push W = η.samples I) (i : I) :
      μ.prob (fun x => ¬ regular η K d (W x i)) ≤ K ^ (-(d:ℝ)) := by
    rw [← prob_push μ (fun x => W x i) (fun z => ¬ regular η K d z), coord_law hW]
    exact irregular_single hk hs
  let bad (i : I) (x : Ω) := ¬ regular η K d (X x i) ∨ ¬ regular η K d (Y x i)
  have he (x) : (¬ ∀ i, regular η K d (X x i) ∧ regular η K d (Y x i)) ↔
      ∃ i ∈ univ, bad i x := by simp only [bad, not_forall, not_and_or, mem_univ, true_and]
  simp_rw [he]
  refine (prob_union_le μ univ bad (b := K ^ (-(d:ℝ)) + K ^ (-(d:ℝ))) ?_).trans ?_
  · intro i _
    exact (prob_or μ _ _).trans (add_le_add (h X hc.left i) (h Y hc.right i))
  rw [card_univ]
  exact le_of_eq (by ring)

end LogRank.Stretched
