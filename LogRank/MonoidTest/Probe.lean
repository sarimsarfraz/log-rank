module

public import LogRank.MonoidTest.Local
public import LogRank.MonoidTest.Rademacher

/-!
# Shared finite tensor tests

Each slot receives one independent uniform family of signs, indexed by
the elements of G. A normalized combination of the translated kernel
vectors gives an isotropic probe in the corresponding coefficient space.
The same draws are used for every subset of slots.
-/
@[expose] public section
noncomputable section
namespace LogRank.MonoidTest
open GroupEntropy Entropy Entropy.Law Finset
open scoped Classical ComplexConjugate InnerProductSpace Matrix

variable {G A : Type} [Group G] [Fintype G] [Fintype A] {P : Table G A}
  {x y z f h k l : G → ℂ}

def shift (g : G) (f : G → ℂ) (t : G) := f (g*t)

omit [Fintype G] in
@[simp] theorem shift_apply (g : G) (f : G → ℂ) (t : G) : shift g f t = f (g*t) := rfl

theorem energy_shift (g : G) (f : G → ℂ) : energy (shift g f) = energy f := by
  rw [energy,energy,uniform_E,uniform_E]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft g) (fun t => ‖f t‖^2)

@[simp] theorem size_shift (g : G) (f : G → ℂ) : size (shift g f) = size f := by
  rw [size,energy_shift,size]

def bump (x : G → ℂ) (t : G) : G → ℂ :=
  ((Real.sqrt (Fintype.card G:ℝ):ℂ)⁻¹) • kernel x t

def probe (x : G → ℂ) (b : G → Bool) : G → ℂ :=
  ∑ t, sgn (b t) • bump x t

theorem probe_apply (x : G → ℂ) (b : G → Bool) (g : G) :
    probe x b g = ∑ t, sgn (b t) * bump x t g := by
  simp only [probe,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem Simple.probe_coeff (hx : Simple P x) (b : G → Bool) : Coeff x (probe x b) :=
  coeff_sum _ _ fun t _ => ((hx.coeff_kernel t).smul _).smul _

variable {I : Type} [Fintype I] [DecidableEq I]

def probes (P : Table G A) (X : I → A) (J : Finset I) (ω : Noise I G) : G → ℂ :=
  ∏ i ∈ J, probe (P.chi (X i)) (ω i)

def test (P : Table G A) (X : I → A) (J : Finset I) (ω : Noise I G) :
    (G → ℂ) →ₗ[ℂ] ℂ where
  toFun f := ip (probes P X J ω * part P X Jᶜ) f
  map_add' f h := by simp only [ip,Pi.add_apply,mul_add,avg_add]
  map_smul' c f := by
    simp only [ip,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_left_comm _ c,avg_mul_left]

theorem test_eq (P : Table G A) (X : I → A) (J : Finset I) (ω : Noise I G) (f : G → ℂ) :
    test P X J ω f = ip (probes P X J ω) (f * star (part P X Jᶜ)) := by
  change ip (probes P X J ω * part P X Jᶜ) f = _
  refine avg_congr fun g => ?_
  simp only [Pi.mul_apply,Pi.star_apply,Complex.star_def,map_mul]
  ring

variable {X : I → A} {J K : Finset I}

omit [Fintype I] in
theorem probes_coeff (hs : Simple P (part P X J)) (ω : Noise I G) :
    Coeff (part P X J) (probes P X J ω) := by
  induction J using Finset.induction_on with
  | empty =>
    rw [part_empty,probes,prod_empty]
    exact (simple_one P).coeff
  | @insert i J hi ih =>
    have h := hs.subset (subset_insert i J)
    have hx := simple_chi P (X i)
    rw [part_insert hi] at hs ⊢
    rw [probes,prod_insert hi]
    exact (hx.probe_coeff _).mul (ih h) hx h hs

omit [Fintype I] in
theorem probes_union (h : Disjoint J K) (ω : Noise I G) :
    probes P X (J ∪ K) ω = probes P X J ω * probes P X K ω := prod_union h

theorem test_supported (hs : Simple P (part P X univ)) (hf : Coeff (part P X J) f)
    (ω : Noise I G) : test P X J ω (f * part P X Jᶜ) = ip (probes P X J ω) f := by
  change ip (probes P X J ω * part P X Jᶜ) _ = _
  have hx := hs.part J
  have hy := hs.part Jᶜ
  rw [part_compl J] at hs
  rw [tensor_ip hx hy hs (probes_coeff hx ω) hf hy.coeff hy.coeff,hy.unit,mul_one]

end LogRank.MonoidTest
