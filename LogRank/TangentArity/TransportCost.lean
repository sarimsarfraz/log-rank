module
public import LogRank.TangentArity.Drift

/-! The budgets in the finite transport induction. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Transport
open Real Finset Entropy Entropy.Law
open ScaleTransfer ScaleTransfer.Coord
open scoped Classical Matrix ComplexConjugate

variable {Ω I : Type} [Fintype Ω] [Fintype I]
  {n : ℕ} {R ε τ : ℝ}
  (s : Site Ω) (P : Law (Fin (n+1) → Ω))
  {w : Law (Ω × Ω)}

lemma Site.KL_nn (p : Law Ω) : 0 ≤ p.KL s.u := KL_nonneg fun x _ => s.full x

lemma Site.total_nn {A : Type} [Fintype A] [DecidableEq A] (p : Law (A → Ω)) :
    0 ≤ p.KL (s.u.samples A) := KL_nonneg fun x _ => full_samples _ s.full x

def excess (x : Ω) := (rest P x).KL (s.u.samples (Fin n))

def fee (ε τ : ℝ) := 16/ε^2 * τ^2

lemma charge_drift (h : Coupled (head P) s.u w) (hR : 0 ≤ R) :
    w.E (fun z => √(R + ‖meanC (head P) s.v‖^2 + excess s P z.1)) ≤
      √(R + P.KL (s.u.samples (Fin (n+1)))) := by
  refine (w.E_sqrt_le (f := fun z => R + ‖meanC (head P) s.v‖^2 + excess s P z.1)
    (fun z => add_nonneg (by positivity) (s.total_nn _))).trans (sqrt_le_sqrt ?_)
  rw [E_add,E_const,h.left (excess s P),split_KL P s.u s.full]
  unfold excess
  linarith only [s.drift (head P)]

def residual (a b : I → ℂ) (z : Ω × Ω) :=
  a + (s.v z.1 - s.v z.2 - meanC (head P) s.v) • b

lemma charge_error (h : Coupled (head P) s.u w) (a b : I → ℂ)
    (he : 0 < ε) (hb : cnorm b ^ 2 ≤ τ) :
    w.E (fun z => √(cnorm (residual s P a b z)^2 + ε^2 * excess s P z.1 + n * fee ε τ)) ≤
      √(cnorm a^2 + ε^2*P.KL (s.u.samples (Fin (n+1))) + (↑(n+1:ℕ):ℝ)*fee ε τ) := by
  have h₀ : 0 ≤ fee ε τ := by unfold fee; positivity
  have hh : ∀ z : Ω × Ω, 0 ≤ cnorm (residual s P a b z)^2 +
      ε^2*excess s P z.1 + n * fee ε τ :=
    fun z => add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (s.total_nn _)))
      (by positivity)
  refine (w.E_sqrt_le hh).trans (sqrt_le_sqrt ?_)
  rw [E_add,E_add,E_const,E_mul_left,h.left (excess s P),split_KL P s.u s.full,
    Nat.cast_succ]
  have h₁ := (h.energy s a b).trans (add_le_add le_rfl
    ((mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 8*√((head P).KL s.u))).trans
      (energy_bound (s.KL_nn _) he)))
  unfold residual excess fee
  linarith only [h₁]

def move {J : Type} [Fintype J] (A : J → I → ℂ) (z : J → ℂ) :=
  ∑ i, z i • A i

def Budget {J : Type} [Fintype J] (A : J → I → ℂ) (r : I → ℂ) (R : ℝ) : Prop :=
  ∀ z, cnorm (r + move A z)^2 ≤ R + ∑ i, ‖z i‖^2

variable {A : Fin (n+1) → I → ℂ} {r : I → ℂ}

omit [Fintype I] [Fintype Ω] in
lemma move_cons (A : Fin (n+1) → I → ℂ) (v : Ω → ℂ) (x : Ω) (y : Fin n → Ω) :
    move A (v ∘ Fin.cons x y) = v x • A 0 + move (fun i : Fin n => A i.succ) (v ∘ y) := by
  rw [move,Fin.sum_univ_succ]
  simp only [Function.comp_apply,Fin.cons_zero,Fin.cons_succ,move]

lemma Budget.next (h : Budget A r R) (x : ℂ) :
    Budget (fun i : Fin n => A i.succ) (r + x • A 0) (R+‖x‖^2) := by
  intro z
  have hh := h (Fin.cons x z)
  rw [move,Fin.sum_univ_succ,Fin.sum_univ_succ] at hh
  simp only [Fin.cons_zero,Fin.cons_succ] at hh
  rw [add_assoc,add_assoc R]
  exact hh

def Distance (F : (I → ℂ) → ℝ) : Prop :=
  ∀ x y, F x - F y ≤ cnorm (x-y)

lemma Distance.shift {F : (I → ℂ) → ℝ} (h : Distance F) (u : I → ℂ) :
    Distance (fun x => F (x+u)) := by
  intro x y
  simpa only [add_sub_add_right_eq_sub] using h (x+u) (y+u)

end LogRank.TangentArity.Transport

