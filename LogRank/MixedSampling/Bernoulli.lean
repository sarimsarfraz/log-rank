module

public import LogRank.MixedSampling.Spec
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal

/-!
# Independent switch averages as polynomials
-/

@[expose] public section
noncomputable section
namespace LogRank.MixedSampling
open Finset
open scoped Classical

open Polynomial
variable {J : Type}

def mean (K : Finset J) (f : Finset J → ℝ) : Polynomial ℝ :=
  ∑ L ∈ K.powerset, C (f L) * X^L.card * (1-X)^(K.card - L.card)

lemma mean_congr (K : Finset J) {f g : Finset J → ℝ} (h : ∀ L ⊆ K, f L = g L) :
    mean K f = mean K g := by
  exact sum_congr rfl fun L hL => by rw [h L (mem_powerset.mp hL)]

@[simp] lemma mean_empty (f : Finset J → ℝ) : mean ∅ f = C (f ∅) := by simp [mean]

variable [DecidableEq J]

lemma mean_insert (f : Finset J → ℝ) {K : Finset J} {j : J} (hj : j ∉ K) :
    mean (insert j K) f = (1-X) * mean K f + X * mean K (fun L => f (insert j L)) := by
  have hd : Disjoint K.powerset (K.powerset.image (insert j)) := by
    refine disjoint_left.mpr ?_
    intro L hL h
    obtain ⟨R,_,rfl⟩ := mem_image.mp h
    exact hj (mem_powerset.mp hL (mem_insert_self _ _))
  have hi : Set.InjOn (insert j) (K.powerset : Set (Finset J)) := by
    intro L hL R hR he
    have hL' : j ∉ L := fun h => hj (mem_powerset.mp hL h)
    have hR' : j ∉ R := fun h => hj (mem_powerset.mp hR h)
    simpa [erase_insert hL',erase_insert hR'] using congrArg (fun M => M.erase j) he
  unfold mean
  rw [powerset_insert,sum_union hd,sum_image hi,mul_sum,mul_sum]
  congr 1
  · refine sum_congr rfl fun L hL => ?_
    have h := card_le_card (mem_powerset.mp hL)
    rw [card_insert_of_notMem hj,show K.card+1-L.card = K.card-L.card+1 by omega,pow_succ]
    ring
  refine sum_congr rfl fun L hL => ?_
  have h : j ∉ L := fun he => hj (mem_powerset.mp hL he)
  rw [card_insert_of_notMem hj,card_insert_of_notMem h,Nat.add_sub_add_right,pow_succ]
  ring

lemma mean_const (K : Finset J) (c : ℝ) : mean K (fun _ => c) = C c := by
  induction K using Finset.induction_on with
  | empty => simp
  | insert j K hj ih => rw [mean_insert _ hj,ih]; ring

lemma mean_zero (K : Finset J) (f : Finset J → ℝ) : eval 0 (mean K f) = f ∅ := by
  induction K using Finset.induction_on with
  | empty => simp
  | insert j K hj ih => simp [mean_insert _ hj,ih]

lemma mean_derivative (K : Finset J) (f : Finset J → ℝ) :
    eval 0 (derivative (mean K f)) = ∑ j ∈ K, (f {j} - f ∅) := by
  induction K using Finset.induction_on with
  | empty => simp
  | insert j K hj ih =>
    rw [mean_insert _ hj,sum_insert hj]
    simp [derivative_mul,mean_zero,ih]
    ring

lemma mean_range (K : Finset J) (f : Finset J → ℝ)
    (hf : ∀ L ⊆ K, f L ∈ Set.Icc (0:ℝ) 1) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    eval x (mean K f) ∈ Set.Icc (0:ℝ) 1 := by
  induction K using Finset.induction_on generalizing f with
  | empty => simpa only [mean_empty,eval_C] using hf ∅ (Subset.refl _)
  | insert j K hj ih =>
    have h₁ := ih f (fun L hL => hf L (hL.trans (subset_insert _ _)))
    have h₂ := ih (fun L => f (insert j L)) (fun _ h => hf _ (insert_subset_insert j h))
    rw [mean_insert _ hj,eval_add,eval_mul,eval_mul,eval_sub,eval_one,eval_X]
    have hh := sub_nonneg.mpr hx.2
    exact ⟨add_nonneg (mul_nonneg hh h₁.1) (mul_nonneg hx.1 h₂.1),
      (add_le_add (mul_le_mul_of_nonneg_left h₁.2 hh)
        (mul_le_mul_of_nonneg_left h₂.2 hx.1)).trans_eq (by ring)⟩

/-- Markov's endpoint bound in the unit interval normalization. -/
lemma endpoint {p : Polynomial ℝ} {d : ℕ} (hd : p.natDegree ≤ d)
    (hp : ∀ x ∈ Set.Icc (0:ℝ) 1, eval x p ∈ Set.Icc (0:ℝ) 1) :
    eval 0 (derivative p) ≤ (d:ℝ)^2 := by
  let r : Polynomial ℝ := C (1 / 2) * (1-X)
  let f : Polynomial ℝ := 1 - C 2 * p.comp r
  have hr : r.natDegree ≤ 1 :=
    (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (by simp))
  have hdeg : f.degree ≤ (d : WithBot ℕ) := by
    have h : f.natDegree ≤ d := by
      refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      refine (natDegree_C_mul_le _ _).trans ?_
      rw [natDegree_comp]
      exact (Nat.mul_le_mul hd hr).trans_eq (Nat.mul_one _)
    exact degree_le_natDegree.trans (by exact_mod_cast h)
  have hval (x : ℝ) (hx : x ∈ Set.Icc (-1:ℝ) 1) : |eval x f| ≤ 1 := by
    have hv : eval x r ∈ Set.Icc (0:ℝ) 1 := by
      simp only [r,eval_mul,eval_C,eval_sub,eval_one,eval_X]
      exact ⟨by linarith [hx.2],by linarith [hx.1]⟩
    have hh := hp _ hv
    change |eval x (1 - C 2 * p.comp r)| ≤ _
    rw [eval_sub,eval_one,eval_mul,eval_C,eval_comp,abs_le]
    exact ⟨by linarith [hh.2],by linarith [hh.1]⟩
  have hh := Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one
    (k := 1) (x := 1) le_rfl hdeg hval
  rw [Function.iterate_one,Chebyshev.derivative_T_eval_one] at hh
  have he : eval 1 (derivative f) = eval 0 (derivative p) := by
    simp [f,r,derivative_mul,derivative_comp,eval_comp]
  rw [he,Int.cast_natCast] at hh
  exact hh

/-- A Boolean switch function sensitive in every direction at zero has
at most d² switches when its Bernoulli mean has degree at most d. -/
theorem sensitivity {d : ℕ} (K : Finset J) (f : Finset J → ℝ)
    (hf : ∀ L ⊆ K, f L = 0 ∨ f L = 1)
    (hs : ∀ j ∈ K, f {j} ≠ f ∅) (hd : (mean K f).natDegree ≤ d) :
    K.card ≤ d^2 := by
  have hv (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) : eval x (mean K f) ∈ Set.Icc (0:ℝ) 1 := by
    apply mean_range _ _ _ _ hx
    intro L hL
    rcases hf L hL with h|h <;> simp [h]
  rcases hf ∅ (empty_subset _) with h0|h0
  · have he (j : J) (hj : j ∈ K) : f {j} - f ∅ = 1 := by
      have h := (hf {j} (singleton_subset_iff.mpr hj)).resolve_left
        (fun h => hs j hj (h.trans h0.symm))
      rw [h,h0,sub_zero]
    have hb := endpoint hd hv
    rw [mean_derivative,sum_congr rfl he,sum_const,nsmul_eq_mul,mul_one] at hb
    exact_mod_cast hb
  have he (j : J) (hj : j ∈ K) : f {j} - f ∅ = -1 := by
    have h := (hf {j} (singleton_subset_iff.mpr hj)).resolve_right
      (fun h => hs j hj (h.trans h0.symm))
    rw [h,h0,zero_sub]
  have hdeg : (1 - mean K f).natDegree ≤ d :=
    (natDegree_sub_le _ _).trans (max_le (by simp) hd)
  have hb := endpoint hdeg (fun x hx => by
    rw [eval_sub,eval_one]
    exact ⟨sub_nonneg.mpr (hv x hx).2,sub_le_self _ (hv x hx).1⟩)
  rw [map_sub,derivative_one,zero_sub,eval_neg,mean_derivative,sum_congr rfl he,sum_const,
    nsmul_eq_mul,mul_neg,mul_one,neg_neg] at hb
  exact_mod_cast hb

#print axioms endpoint
#print axioms sensitivity

end LogRank.MixedSampling
