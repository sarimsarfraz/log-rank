module
public import LogRank.Heat.Asymmetric

/-!
# Finite walks on an additive commutative monoid

All sums are pushforwards of independent samples. Distinct letter
sequences may coalesce. No subtraction or cancellation is assumed.
-/

@[expose] public section
noncomputable section
namespace LogRank.MonoidHeat
open Entropy Finset Real
open scoped Classical

variable {M : Type} [Fintype M] [AddCommMonoid M] (μ ν : Law M)

def shift (a : M) : Law M := μ.push (fun x => x+a)

theorem E_shift (a : M) (f : M → ℝ) : (shift μ a).E f = μ.E (fun x => f (x+a)) :=
  μ.E_push _ _

@[simp] theorem shift_zero : shift μ 0 = μ := by
  apply Law.ext_E
  simp [E_shift]

def conv : Law M := (μ.pair ν).push (fun x => x.1 + x.2)

theorem E_conv (f : M → ℝ) : (conv μ ν).E f = μ.E fun x => ν.E fun y => f (x+y) := by
  rw [conv, Law.E_push, Law.E_pair]

theorem conv_comm : conv μ ν = conv ν μ := by
  apply Law.ext_E
  intro f
  rw [E_conv,E_conv,Law.E_comm]
  simp [add_comm]

theorem conv_assoc (ρ : Law M) : conv (conv μ ν) ρ = conv μ (conv ν ρ) := by
  apply Law.ext_E
  intro f
  simp only [E_conv,add_assoc]

@[simp] theorem conv_zero : conv μ (Law.atom 0) = μ := by
  apply Law.ext_E
  simp [E_conv]

@[simp] theorem zero_conv : conv (Law.atom 0) μ = μ := by
  rw [conv_comm,conv_zero]

def walk : ℕ → Law M
  | 0 => Law.atom 0
  | n+1 => conv μ (walk n)

@[simp] theorem walk_zero : walk μ 0 = Law.atom 0 := rfl

theorem walk_succ (n : ℕ) : walk μ (n+1) = conv μ (walk μ n) := rfl

@[simp] theorem walk_one : walk μ 1 = μ := by
  rw [walk_succ, walk_zero, conv_zero]

theorem walk_add (n m : ℕ) : walk μ (n+m) = conv (walk μ n) (walk μ m) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_add, walk_succ, walk_succ, ih, conv_assoc]

theorem E_walk_succ (n : ℕ) (f : M → ℝ) :
    (walk μ (n+1)).E f = μ.E fun x => (walk μ n).E fun y => f (x+y) := by
  rw [walk_succ, E_conv]

theorem E_walk_add (n m : ℕ) (f : M → ℝ) :
    (walk μ (n+m)).E f = (walk μ n).E fun x => (walk μ m).E fun y => f (x+y) := by
  rw [walk_add, E_conv]

theorem E_samples_sum_fin (n : ℕ) (f : M → ℝ) :
    (μ.samples (Fin n)).E (fun x => f (∑ i, x i)) = (walk μ n).E f := by
  induction n generalizing f with
  | zero =>
    rw [walk_zero,Law.atom_E]
    simp
  | succ n ih =>
    rw [Law.E_samples_succ,E_walk_succ]
    refine μ.E_congr fun x _ => ?_
    simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
    exact ih (fun y => f (x+y))

variable {I : Type} [Fintype I] [DecidableEq I]

theorem E_samples_sum (f : M → ℝ) :
    (μ.samples I).E (fun x => f (∑ i, x i)) = (walk μ (Fintype.card I)).E f := by
  rw [← E_samples_sum_fin]
  let e := Fintype.equivFin I
  refine Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl M)) _ _ fun x => ?_
  simp only [Law.samples_apply,Equiv.arrowCongr_apply,Equiv.refl_apply,Function.comp_apply]
  rw [e.symm.sum_comp x,e.symm.prod_comp (fun i => μ (x i))]

theorem push_samples_sum (I : Type) [Fintype I] [DecidableEq I] :
    (μ.samples I).push (fun x => ∑ i, x i) = walk μ (Fintype.card I) := by
  apply Law.ext_E
  intro f
  rw [Law.E_push,E_samples_sum]

/-- Each step holds with probability one half and otherwise draws from μ. -/
def lazyStep : Law M where
  mass x := (Law.atom (0:M) x + μ x) / 2
  nn x := div_nonneg (add_nonneg ((Law.atom 0).nn x) (μ.nn x)) (by norm_num)
  total := by rw [← sum_div, sum_add_distrib, Law.total, Law.total]; norm_num

theorem E_lazyStep (f : M → ℝ) : (lazyStep μ).E f = (f 0 + μ.E f) / 2 := by
  have he : (lazyStep μ).E f = ((Law.atom 0).E f + μ.E f) / 2 := by
    simp only [Law.E, lazyStep, div_mul_eq_mul_div, ← sum_div, add_mul, sum_add_distrib]
  rwa [Law.atom_E] at he

def p (t : ℕ) : Law M := walk (lazyStep μ) t

end LogRank.MonoidHeat
