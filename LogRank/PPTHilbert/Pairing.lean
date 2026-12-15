module
public import LogRank.PPTHilbert.Basic

/-! Contractions on marks and the real reference score. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X Y I J K L : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
  [Fintype K] [Fintype L]

def mix (T : Mat X) (A : X → Matrix I J ℂ) (x : X) :=
  ∑ y, T x y • A y

def pairing (T : Mat X) (A B : X → Matrix I J ℂ) :=
  ∑ x, ∑ y, T x y * hs (A x) (B y)

variable {T : Mat X}

omit [Fintype I] [Fintype J] in
lemma mix_apply (T : Mat X) (A : X → Matrix I J ℂ) (x : X) (i : I) (j : J) :
    mix T A x i j = (T *ᵥ fun y => A y i j) x := by
  simp only [mix,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,mulVec,dotProduct]

lemma mix_mass (h : Contraction T) (A : X → Matrix I J ℂ) :
    ∑ x, mass (mix T A x) ≤ ∑ x, mass (A x) := by
  simp only [mass_eq,mix_apply]
  rw [sum_comm,sum_comm (f := fun x : X => fun j : J => ∑ i, ‖A x i j‖ ^ 2)]
  refine sum_le_sum fun j _ => ?_
  rw [sum_comm,sum_comm (f := fun x : X => fun i : I => ‖A x i j‖ ^ 2)]
  exact sum_le_sum fun i _ => h (fun y => A y i j)

lemma pairing_mix (T : Mat X) (A B : X → Matrix I J ℂ) :
    pairing T A B = ∑ x, hs (A x) (mix T B x) := by
  simp only [pairing,hs,mix,Matrix.mul_sum,Matrix.mul_smul,trace_sum,trace_smul,smul_eq_mul]

lemma pairing_real (h : T.IsHermitian) (A : X → Matrix I J ℂ) :
    ((pairing T A A).re : ℂ) = pairing T A A := by
  apply Complex.conj_eq_iff_re.mp
  simp only [pairing,map_sum,map_mul,hs_adj]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [← Complex.star_def,h.apply]

lemma pairing_cs (h : Contraction T) (A B : X → Matrix I J ℂ) :
    ‖pairing T A B‖^2 ≤ (∑ x, mass (A x)) * ∑ y, mass (B y) := by
  rw [pairing_mix]
  exact (family_cs A (mix T B)).trans
    (mul_le_mul_of_nonneg_left (mix_mass h B) (sum_nonneg fun _ _ => mass_nonneg _))

lemma pairing_sub (T : Mat X) (A B C : X → Matrix I J ℂ) :
    pairing T A B - pairing T A C = pairing T A (fun x => B x - C x) := by
  simp only [pairing,hs,Matrix.mul_sub,trace_sub,mul_sub,sum_sub_distrib]

lemma pairing_deficit (ht : T.IsHermitian) (h : Contraction T)
    (A B : X → Matrix I J ℂ) (ha : ∑ x, mass (A x) = 1) (hb : ∑ x, mass (B x) = 1) :
    ‖pairing T A B - ((pairing T A A).re:ℂ)‖^2 ≤ 2*(1-(∑ x, hs (A x) (B x)).re) := by
  rw [pairing_real ht,pairing_sub]
  refine (pairing_cs h _ _).trans ?_
  simp only [mass_sub,sum_sub_distrib,sum_add_distrib,← Finset.mul_sum,
    Complex.re_sum,ha,hb]
  exact le_of_eq (by ring)

end LogRank.PPT
