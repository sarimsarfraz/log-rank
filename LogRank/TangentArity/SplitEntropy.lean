module
public import LogRank.TangentArity.Maximal

/-! Splitting off one coordinate of an arbitrary law relative to a product. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Transport
open Real Finset Entropy Entropy.Law
open scoped Classical

variable {Ω : Type} [Fintype Ω] {n : ℕ}
  (P : Law (Fin (n+1) → Ω)) (u : Law Ω)

def head : Law Ω where
  mass x := ∑ y : Fin n → Ω, P (Fin.cons x y)
  nn _ := sum_nonneg fun y _ => P.nn _
  total := by
    have hh := Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Ω)) P
    rw [Fintype.sum_prod_type,P.total] at hh
    exact hh

def rest (x : Ω) : Law (Fin n → Ω) :=
  if h : 0 < head P x then
    ⟨fun y => P (Fin.cons x y) / head P x,fun _ => div_nonneg (P.nn _) h.le,by
      rw [← sum_div]; exact div_self h.ne'⟩
  else atom (fun _ => x)

lemma cons_mass (x : Ω) (y : Fin n → Ω) :
    P (Fin.cons x y) = head P x * rest P x y := by
  rcases ((head P).nn x).eq_or_lt with h|h
  · rw [← h,zero_mul]
    exact (sum_eq_zero_iff_of_nonneg (s := univ)
      (fun z _ => P.nn (Fin.cons x z))).mp h.symm y (mem_univ _)
  rw [rest,dite_eq_left h]
  exact (mul_div_cancel₀ _ h.ne').symm

lemma split_mean (f : (Fin (n+1) → Ω) → ℝ) :
    P.E f = (head P).E (fun x => (rest P x).E (fun y => f (Fin.cons x y))) := by
  rw [E,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Ω))
    (fun z => P z * f z), Fintype.sum_prod_type]
  simp only [E,mul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
    show P (Fin.cons x y) * f (Fin.cons x y) = _ by rw [cons_mass,mul_assoc]

lemma full_samples (hu : ∀ x, 0 < u x) {I : Type} [Fintype I] [DecidableEq I]
    (z : I → Ω) : 0 < u.samples I z :=
  prod_pos fun _ _ => hu _

theorem split_KL (hu : ∀ x, 0 < u x) :
    P.KL (u.samples (Fin (n+1))) = (head P).KL u +
      (head P).E (fun x => (rest P x).KL (u.samples (Fin n))) := by
  rw [KL,split_mean,KL,← E_add]
  refine E_congr _ fun x hx => ?_
  rw [KL,← (rest P x).E_const (log (head P x) - log (u x)), ← E_add]
  refine E_congr _ fun y hy => ?_
  rw [cons_mass, log_mul hx.ne' hy.ne', samples_apply,Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]
  change _ - log (u x * (u.samples (Fin n)) y) = _
  rw [log_mul (hu _).ne' (full_samples u hu y).ne']
  ring

lemma condition_KL (P : Law Ω) (S : Ω → Prop) (h : 0 < P.prob S) :
    (P.condition S).KL P = -log (P.prob S) := by
  rw [KL,← (P.condition S).E_const (-log (P.prob S))]
  refine E_congr _ fun x hx => ?_
  obtain ⟨hp,hs⟩ := (P.condition_pos_iff S h x).mp hx
  rw [condition_apply _ _ h,ite_eq_left hs,log_div hp.ne' h.ne']
  ring

end LogRank.TangentArity.Transport

