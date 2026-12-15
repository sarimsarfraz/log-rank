module
public import LogRank.Heat.Laws

/-! Products of independent translates of a finite walk. -/

@[expose] public section
noncomputable section
namespace LogRank
open Finset Real
open scoped Classical

namespace Entropy.Law
variable {G : Type} [Fintype G] [AddCommGroup G] (w : Law G)

def shift (a : G) : Law G := w.push (fun x => x+a)

theorem shift_apply (a y : G) : w.shift a y = w (y-a) := by
  rw [shift,push_apply,E]
  simp only [← eq_sub_iff_add_eq,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]

theorem E_shift (a : G) (f : G → ℝ) : (w.shift a).E f = w.E (fun x => f (x+a)) :=
  w.E_push _ _

theorem KL_shift (a : G) :
    (w.shift a).KL w = w.E (fun x => log (w x) - log (w (x+a))) := by
  rw [KL,E_shift]
  simp only [shift_apply,add_sub_cancel_right]

theorem walk_walk (n t : ℕ) : (w.walk t).walk n = w.walk (n*t) := by
  induction n with
  | zero => simp
  | succ n ih => rw [walk_succ,ih,Nat.succ_mul,walk_add,conv_comm]

theorem E_samples_sum_fin (n : ℕ) (f : G → ℝ) :
    (w.samples (Fin n)).E (fun x => f (∑ i, x i)) = (w.walk n).E f := by
  induction n generalizing f with
  | zero =>
    rw [walk_zero,atom_E]
    simp
  | succ n ih =>
    rw [E_samples_succ,walk_succ,E_conv]
    refine w.E_congr fun x _ => ?_
    simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
    exact ih (fun y => f (x+y))

variable {I : Type} [Fintype I] [DecidableEq I]

theorem E_samples_sum (f : G → ℝ) :
    (w.samples I).E (fun x => f (∑ i, x i)) = (w.walk (Fintype.card I)).E f := by
  rw [← E_samples_sum_fin]
  let e := Fintype.equivFin I
  refine Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl G)) _ _ fun x => ?_
  simp only [samples_apply,Equiv.arrowCongr_apply,Equiv.refl_apply,Function.comp_apply]
  rw [e.symm.sum_comp x,e.symm.prod_comp (fun i => w (x i))]

theorem push_samples_sum (I : Type) [Fintype I] [DecidableEq I] :
    (w.samples I).push (fun x => ∑ i, x i) = w.walk (Fintype.card I) := by
  apply ext_E
  intro f
  rw [E_push,E_samples_sum]

/-- Independently add noise of law w to each component of a tuple. -/
def noisy (a : I → G) : Law (I → G) := tensor (fun i => w.shift (a i))

theorem noisy_shift (a : I → G) : w.noisy a = (w.samples I).shift a := by
  ext y
  simp only [noisy,tensor_apply,shift_apply,samples_apply,Pi.sub_apply]

theorem E_noisy (a : I → G) (f : (I → G) → ℝ) :
    (w.noisy a).E f = (w.samples I).E (fun y => f (y+a)) := by
  rw [noisy_shift,E_shift]

theorem noisy_pos (hw : ∀ x, 0 < w x) (a y : I → G) : 0 < w.noisy a y := by
  rw [noisy_shift,shift_apply,samples_apply]
  exact prod_pos fun _ _ => hw _

theorem push_noisy_sum (a : I → G) :
    (w.noisy a).push (fun x => ∑ i, x i) = (w.walk (Fintype.card I)).shift (∑ i, a i) := by
  apply ext_E
  intro f
  rw [E_push,E_noisy,E_shift]
  simp only [Pi.add_apply,sum_add_distrib]
  exact E_samples_sum w (fun z => f (z+∑ i, a i))

theorem KL_noisy (hw : ∀ x, 0 < w x) (a : I → G) :
    (w.noisy a).KL (w.samples I) = ∑ i, (w.shift (a i)).KL w :=
  KL_tensor _ (fun _ => w) (fun _ _ _ => hw _)

end Entropy.Law

namespace Heat.Kernel
open Entropy Entropy.Law

variable {G : Type} [Fintype G] [AddCommGroup G] {η : Law G} (W : Kernel η)
  {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
theorem D_eq_KL (t : ℕ) (a : G) : W.D t a = ((W.p t).shift a).KL (W.p t) :=
  ((W.p t).KL_shift a).symm

theorem KL_noisy {t : ℕ} (ht : 1 ≤ t) (a : I → G) :
    ((W.p t).noisy a).KL ((W.p t).samples I) = ∑ i, W.D t (a i) := by
  rw [Law.KL_noisy _ (W.p_pos ht)]
  simp only [W.D_eq_KL]

end Heat.Kernel
end LogRank
