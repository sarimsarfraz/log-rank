module
public import LogRank.CharacterMonoid.Decode
public import LogRank.MonoidTest.Local
public import LogRank.GroupFourier.Weights

/-!
# The normalized Fourier blocks of a sign function

Multiplying an expanded unit vector by its degree gives the unit
L² normalization for coefficient functions. This is the normalization
used for all linear tests in the polynomial argument.
-/

@[expose] public section
noncomputable section
namespace LogRank.SolvableSquare
open Entropy GroupEntropy CharacterMonoid CharacterMonoid.Key MonoidTest Finset
open scoped Classical ComplexConjugate Matrix InnerProductSpace

variable {G A : Type} [Group G] [Fintype G] [Fintype A] {P : Table G A}


theorem sum_keys {B : Type} [AddCommMonoid B] (f : Key P → B) :
    ∑ k, f k = f bad + ∑ a, f (letter a) := by
  rw [← (equivOption P).symm.sum_comp f,Fintype.sum_option]
  rfl

theorem letters_apply (μ : Law A) (a : A) : letters P μ (letter a) = μ a := by
  rw [letters,Law.push_apply,← μ.E_indicator a]
  exact μ.E_congr fun x _ => by
    by_cases h : a = x <;> simp [h]

theorem letters_bad (μ : Law A) : letters P μ bad = 0 := by
  rw [letters,Law.push_apply]
  simp

theorem degree_mul {a b c : A}
    (h : (letter a : Key P) + letter b = letter c) :
    (P.dim c:ℂ) = (P.dim a:ℂ) * P.dim b := by
  simpa using congrFun (letter_add.mp h) 1

def bundle (η : Law (Key P)) (u : Key P → G → ℂ) (s : Key P) : G → ℂ :=
  if s = bad then 0 else
    ∑ p : Key P × Key P with p.1+p.2=s,
      ((η p.1 * η p.2:ℝ):ℂ) • (u p.1 * u p.2)

theorem bundle_coeff {η : Law (Key P)} {u : Key P → G → ℂ}
    (hu : ∀ a, Coeff (charVal a) (u a)) (s : Key P) :
    Coeff (charVal s) (bundle η u s) := by
  unfold bundle
  split
  · exact coeff_zero _
  rename_i hs
  apply coeff_sum
  intro p hp
  have he := (mem_filter.mp hp).2
  subst s
  rw [charVal_add hs]
  exact ((hu _).mul (hu _) (charVal_simple _) (charVal_simple _)
    (by rw [← charVal_add hs]; exact charVal_simple _)).smul _

variable (P) (f : G → Bool)

def base : Law A where
  mass := P.probability f
  nn := (P.probability_law f).1
  total := (P.probability_law f).2

def tone (a : Key P) := (P.dim (label a):ℂ) • P.wave f (label a)

theorem coeff_tone (a : Key P) : Coeff (charVal a) (tone P f a) :=
  (coeff_expand P _ (P.vector f _)).smul _

theorem size_tone {a : Key P} (ha : 0 < letters P (base P f) a) : size (tone P f a) = 1 := by
  cases a with
  | bad => rw [letters_bad] at ha; exact (lt_irrefl _ ha).elim
  | letter a =>
    rw [letters_apply] at ha
    unfold size tone Table.wave
    rw [energy_expand,label_letter,P.vector_unit f a ha.ne']
    norm_num

def partSum (c : A) : G → ℂ :=
  ∑ a, ∑ b, if (letter a : Key P) + letter b = letter c then P.term f a b else 0

theorem bundle_letter (c : A) :
    bundle (letters P (base P f)) (tone P f) (letter c) = (P.dim c:ℂ) • partSum P f c := by
  rw [bundle,ite_eq_right letter_ne_bad,sum_filter,Fintype.sum_prod_type,sum_keys]
  simp only [bad_add,bad_ne_letter,ite_false,sum_const_zero,zero_add,partSum,Finset.smul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_keys]
  simp only [add_bad,bad_ne_letter,ite_false,zero_add]
  refine sum_congr rfl fun b _ => ?_
  by_cases h : (letter a : Key P) + letter b = letter c
  · rw [ite_eq_left h,ite_eq_left h,letters_apply,letters_apply,degree_mul h]
    simp only [base,tone,label_letter,Table.term,smul_mul_assoc,mul_smul_comm,smul_smul]
    congr 1
    ring
  rw [ite_eq_right h,ite_eq_right h,smul_zero]

end LogRank.SolvableSquare
