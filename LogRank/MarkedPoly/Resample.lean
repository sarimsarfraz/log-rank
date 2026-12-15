module

public import LogRank.MarkedPoly.Spec
public import LogRank.SolvableSquare.Remainder

/-!
# Resampling a pair without changing data outside the pair

Condition the input row on the output row total. Two output letters
then come from an independent product law before the total is
observed. Any statistic unchanged by an equal-sum replacement can
stay fixed through this averaging.
-/

@[expose] public section
noncomputable section
namespace LogRank.MarkedPoly
open Entropy Entropy.Law GroupEntropy CharacterMonoid CharacterMonoid.Key MonoidTest Finset Real
open scoped Classical ComplexConjugate InnerProductSpace Matrix

open MonoidRows Heat
variable {A I : Type} [Fintype A] [AddCommMonoid A] [Fintype I] [DecidableEq I]
  (μ : Law A) {j k : I}

/-- The two slots being redrawn are invisible except for their sum. -/
def Fixed (j k : I) {Z : Type} (f : (I → A) × (I → A) → Z) : Prop :=
  ∀ x y y' : I → A, (∀ i, i ≠ j → i ≠ k → y i = y' i) →
    y j + y k = y' j + y' k → f (x,y) = f (x,y')

/-- The extra variable is allowed to depend on the first pair only
through the value of its sum. -/
theorem E_total (g : A × A → A × A → ℝ) (hg : ∀ p q, total p = total q → g p = g q) :
    (μ.pair μ).E (fun p => g p p) =
      (μ.pair μ).E fun p => ∑ l with total l = total p, weight μ l * g p l := by
  rw [← E_posterior (μ.pair μ) total (fun p => g p p)]
  refine E_congr _ fun p hp => ?_
  rw [Law.E,sum_filter]
  refine sum_congr rfl fun l _ => ?_
  rw [posterior_apply _ _ hp]
  by_cases he : total l = total p
  · rw [ite_eq_left he,ite_eq_left he,hg l p he,weight,denom,he,push_eq_prob]
  rw [ite_eq_right he,ite_eq_right he,zero_div,zero_mul]

def place (j k : I) (y : I → A) (l : A × A) :=
  Function.update (Function.update y j l.1) k l.2

omit [Fintype A] [AddCommMonoid A] [Fintype I] in
lemma place_both (h : j ≠ k) (y : I → A) (l : A × A) :
    (place j k y l j,place j k y l k) = l := by
  simp [place,Function.update_of_ne h]

omit [Fintype A] [AddCommMonoid A] [Fintype I] in
lemma place_away (y : I → A) (l : A × A) {i : I} (hj : i ≠ j) (hk : i ≠ k) :
    place j k y l i = y i := by
  simp [place,Function.update_of_ne hj,Function.update_of_ne hk]

omit [AddCommMonoid A] in
theorem E_place (j k : I) (g : (I → A) → ℝ) :
    (μ.samples I).E (fun y => (μ.pair μ).E (fun l => g (place j k y l))) =
      (μ.samples I).E g := by
  simp only [E_pair,place]
  exact (E_update μ j (fun y => μ.E (fun a => g (Function.update y k a)))).trans
    (E_update μ k g)

theorem E_sample_total (h : j ≠ k) (f : (I → A) → A × A → ℝ)
    (hf : ∀ y y' : I → A, (∀ i, i ≠ j → i ≠ k → y i = y' i) →
      y j + y k = y' j + y' k → f y = f y') :
    (μ.samples I).E (fun y => f y (y j,y k)) =
      (μ.samples I).E (fun y => ∑ l with total l = y j + y k, weight μ l * f y l) := by
  rw [← E_place μ j k,← E_place μ j k (fun y =>
    ∑ l with total l = y j + y k, weight μ l * f y l)]
  refine E_congr _ fun y _ => ?_
  have hj (l : A × A) : place j k y l j + place j k y l k = total l :=
    congrArg total (place_both h y l)
  simp only [place_both h,hj]
  refine E_total μ (fun p => f (place j k y p)) fun p q hp => hf _ _ ?_ ?_
  · intro i hi hi'
    rw [place_away _ _ hi hi',place_away _ _ hi hi']
  rwa [hj,hj]

omit [Fintype A] in
lemma total_fixed (h : j ≠ k) {y y' : I → A}
    (he : ∀ i, i ≠ j → i ≠ k → y i = y' i) (hs : y j + y k = y' j + y' k) :
    ∑ i, y i = ∑ i, y' i := by
  rw [SolvableSquare.total_pair h,SolvableSquare.total_pair h,hs]
  exact congrArg (_ + ·) (sum_congr rfl fun i hi =>
    he i (mem_erase.mp (mem_erase.mp hi).2).1 (mem_erase.mp hi).1)

theorem E_redraw (h : j ≠ k) (f : (I → A) × (I → A) → A × A → ℝ) (hf : Fixed j k f) :
    (draw μ I).E (fun t => f t (t.2 j,t.2 k)) =
      (draw μ I).E fun t => ∑ l with total l = t.2 j + t.2 k, weight μ l * f t l := by
  let m := μ.samples I
  let g (y : I → A) (l : A × A) :=
    (posterior m (fun w => ∑ i, w i) y).E (fun x => f (x,y) l)
  have hg : ∀ y y' : I → A, (∀ i, i ≠ j → i ≠ k → y i = y' i) →
      y j + y k = y' j + y' k → g y = g y' := by
    intro y y' he hs
    funext l
    unfold g
    rw [posterior_eq m (fun w => ∑ i, w i) (total_fixed h he hs)]
    exact E_congr _ fun x _ => congrFun (hf x y y' he hs) l
  rw [← E_swap μ (fun t => f t (t.2 j,t.2 k)),← E_swap μ (fun t =>
    ∑ l with total l = t.2 j + t.2 k, weight μ l * f t l),E_draw,E_draw]
  refine (E_sample_total μ h g hg).trans ?_
  refine E_congr _ fun y _ => ?_
  simp only [E_sum_finset,E_mul_left,g,m]

theorem score_law (h : j ≠ k) :
    (draw μ I).push (fun t => t.2 j + t.2 k) = (μ.pair μ).push total := by
  apply ext_E
  intro f
  rw [E_push,E_push,E_right μ (fun y => f (y j + y k)),E_pair]
  exact E_two μ h (fun a b => f (a+b))

end LogRank.MarkedPoly
