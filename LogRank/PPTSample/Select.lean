module
public import LogRank.PPTSample.Window

/-!
# Averaging independent lengths and selecting one tuple for all patterns
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Sample
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X : Type} {A R : X → Type} [Fintype X] [DecidableEq X]
  [∀ j, Fintype (A j)] [∀ j, Nonempty (A j)]
  [∀ j, Fintype (R j)] [∀ j, DecidableEq (R j)]

def swap (A : X → Type) (j : X) : Equiv.Perm ((∀ i, A i) × A j) :=
  let s : (∀ i, A i) × A j → (∀ i, A i) × A j :=
    fun z => (Function.update z.1 j z.2,z.1 j)
  have h : ∀ z, s (s z) = z := fun z => by
    simp only [s,Function.update_idem,Function.update_eq_self,Function.update_self,Prod.mk.eta]
  ⟨s,s,h,h⟩

theorem coordinate (j : X) (f : (∀ i, A i) → ℝ) :
    (equiprobable (∀ i, A i)).E f =
      (equiprobable (∀ i, A i)).E (fun a =>
        (equiprobable (A j)).E (fun b => f (Function.update a j b))) := by
  calc
    _ = (equiprobable (∀ i, A i)).E (fun a => (equiprobable (A j)).E (fun _ => f a)) := by
      simp only [Law.E_const]
    _ = _ := by
      rw [uniform_prod (fun a (_ : A j) => f a),
        uniform_prod (fun a b => f (Function.update a j b)),equiprobable_E,equiprobable_E]
      exact congrArg (_ * ·) (Equiv.sum_comp (swap A j) (fun z => f z.1)).symm

omit [DecidableEq X] in
lemma average_square (μ : Law X) (f : X → ℝ) :
    (μ.E f)^2 ≤ μ.E (fun x => (f x)^2) := by
  let a := μ.E f
  have h : 0 ≤ μ.E (fun x => ((f x)^2 - 2*a*f x) + a^2) :=
    μ.E_nonneg fun x => by nlinarith only [sq_nonneg (f x-a)]
  rw [Law.E_add,Law.E_sub,Law.E_mul_left,Law.E_const] at h
  unfold a at h
  linarith

omit [DecidableEq X] in
lemma root_bound (μ : Law X) (f : X → ℝ) (hf : ∀ x, 0 ≤ f x)
    {D Z : ℝ} (h : μ.E f ≤ 8*D*Z) :
    μ.E (fun x => √(2 * f x)) ≤ 4 * √(D * Z) := by
  have h₀ := μ.E_nonneg hf
  have hn : 0 ≤ D * Z := by linarith only [h₀,h]
  apply le_of_sq_le_sq _ (by positivity)
  refine (average_square μ _).trans ?_
  simp only [show ∀ x, (√(2*f x))^2 = 2*f x from fun x =>
    Real.sq_sqrt (by have := hf x; positivity)]
  rw [Law.E_mul_left,mul_pow,Real.sq_sqrt hn]
  linarith only [h]

omit [DecidableEq X] in
lemma pick [Nonempty X] (f : X → ℝ) {d : ℝ} (h : (equiprobable X).E f ≤ d) :
    ∃ x, f x ≤ d := by
  rw [equiprobable_E,one_div,inv_mul_le_iff₀ (by positivity),
    ← nsmul_eq_mul,← card_univ,← sum_const] at h
  obtain ⟨x,_,hx⟩ := exists_le_of_sum_le univ_nonempty h
  exact ⟨x,hx⟩

theorem select (k : X → ℕ) (F : (∀ j, Length (k j)) → Bits R → ℝ)
    {D Z : ℝ} (hf : ∀ l b, 0 ≤ F l b)
    (he : ∀ b, (equiprobable (∀ j, Length (k j))).E (fun l => F l b) ≤ 8 * D * Z) :
    ∃ l, (equiprobable (Bits R)).E (fun b => √(2 * F l b)) ≤ 4 * √(D * Z) := by
  apply pick
  rw [Law.E_comm]
  exact Law.E_le_of_forall_le _ fun b _ => root_bound _ _ (fun l => hf l b) (he b)

end LogRank.PPT.Sample
