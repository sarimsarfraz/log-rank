module

public import LogRank.MonoidTest.Probe

/-!
# Isotropy and the upper bound

The coordinate probes have covariance given by the character kernel.
For an arbitrary signal f, the second moment of the test is exactly
the squared norm of its projected coefficient on J. This projection
is contractive whenever the total is irreducible.
-/
@[expose] public section
noncomputable section
namespace LogRank.MonoidTest
open GroupEntropy Entropy Entropy.Law Finset
open scoped Classical ComplexConjugate InnerProductSpace Matrix

variable {G A : Type} [Group G] [Fintype G] [Fintype A] {P : Table G A}
  {x y z f h k l : G → ℂ}

variable [DecidableEq G]

omit [Group G] in
theorem avg_signs (F H : G → ℂ) :
    avg (fun ω : G → Bool =>
      conj (∑ s, sgn (ω s) * F s) * (∑ t, sgn (ω t) * H t)) = ∑ t, conj (F t) * H t := by
  simp only [map_sum,map_mul,conj_sgn,sum_mul,mul_sum]
  rw [avg_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [avg_sum,sum_eq_single_of_mem s (mem_univ _)]
  · simp only [mul_mul_mul_comm (sgn _) _ (sgn _),sgn_sq,one_mul,avg_const]
  intro t _ ht
  simp only [mul_mul_mul_comm (sgn _) _ (sgn _),avg_mul_right,sgn_cov,ht,
    ite_false,zero_mul]

theorem probe_cov (hx : Simple P x) (g h : G) :
    avg (fun ω : G → Bool => conj (probe x ω g) * probe x ω h) = kernel x g h := by
  simp only [probe_apply]
  rw [avg_signs,← hx.reproducing g h,avg,mul_sum]
  refine sum_congr rfl fun t _ => ?_
  simp only [bump,Pi.smul_apply,smul_eq_mul,map_mul,map_inv₀,Complex.conj_ofReal,hx.hermitian _ _]
  rw [mul_mul_mul_comm,← sq,inv_pow,← Complex.ofReal_pow,Real.sq_sqrt (Nat.cast_nonneg _),
    Complex.ofReal_natCast]

variable {I : Type} [Fintype I] [DecidableEq I] {X : I → A} {J : Finset I}

omit [Fintype I] [DecidableEq I] [DecidableEq G] in
theorem part_kernel (P : Table G A) (X : I → A) (J : Finset I) (g h : G) :
    kernel (part P X J) g h = ∏ i ∈ J, kernel (P.chi (X i)) g h := by
  simp only [kernel,part,Finset.prod_apply,prod_mul_distrib]

theorem probes_cov (P : Table G A) (X : I → A) (J : Finset I) (g h : G) :
    avg (fun ω : Noise I G => conj (probes P X J ω g) * probes P X J ω h) =
      kernel (part P X J) g h := by
  simp only [probes,Finset.prod_apply,map_prod,← prod_mul_distrib,part_kernel]
  rw [avg_independent J (fun i b => conj (probe (P.chi (X i)) b g) * probe (P.chi (X i)) b h)]
  exact prod_congr rfl fun i _ => probe_cov (simple_chi P _) g h

theorem avg_pair_noise {S T : Type} [Fintype S] [Fintype T] (u v : S → T → ℂ) :
    avg (fun t => avg (fun i => u i t) * avg (fun j => v j t)) =
      avg (fun i => avg (fun j => avg (fun t => u i t * v j t))) := by
  symm
  conv_lhs =>
    arg 1
    ext i
    rw [avg_comm]
  rw [avg_comm]
  simp only [avg_mul_right,avg_mul_left]

theorem probe_expect (P : Table G A) (X : I → A) (J : Finset I) (f h : G → ℂ) :
    avg (fun ω : Noise I G => conj (ip (probes P X J ω) f) * ip (probes P X J ω) h) =
      ip f (project (part P X J) h) := by
  simp only [ip,conj_avg,map_mul,starRingEnd_self_apply]
  have he := avg_pair_noise
    (fun g ω => probes P X J ω g * conj (f g))
    (fun g ω => conj (probes P X J ω g) * h g)

  rw [he]
  refine avg_congr fun g => ?_
  rw [project,← avg_mul_left]
  refine avg_congr fun t => ?_
  rw [← probes_cov,← avg_mul_left,← avg_mul_left]
  exact avg_congr fun ω => by ring

theorem probes_energy (hx : Simple P (part P X J)) (f : G → ℂ) :
    energy (fun ω : Noise I G => ip (probes P X J ω) f) = energy (project (part P X J) f) := by
  apply Complex.ofReal_injective
  rw [← ip_self,← hx.projection_energy,hx.project_adjoint]
  exact probe_expect P X J f f

theorem test_energy (hx : Simple P (part P X J)) (f : G → ℂ) :
    energy (fun ω : Noise I G => test P X J ω f) =
      energy (project (part P X J) (f * star (part P X Jᶜ))) := by
  simp only [test_eq]
  exact probes_energy hx _

omit [DecidableEq G] in
theorem drop_contract (hx : Simple P x) (hy : Simple P y) (hxy : Simple P (x*y))
    (f : G → ℂ) : energy (project x (f*star y)) ≤ energy f := by
  let p := project x (f*star y)
  have hp := hx.project_coeff (f*star y)
  have hs : ip (p*y) f = (energy p:ℂ) := by
    refine Eq.trans ?_ (hx.projection_energy (f*star y))
    change ip (p*y) f = ip p (f*star y)
    refine avg_congr fun g => ?_
    simp only [Pi.mul_apply,Pi.star_apply,Complex.star_def,map_mul]
    ring
  have hb := norm_ip_le (p*y) f
  rw [hs,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (energy_nonneg _),
    tensor_size hx hy hxy hp hy.coeff,show size y = 1 by rw [size,hy.energy_one,Real.sqrt_one],
    mul_one] at hb
  have he : size p ≤ size f := by
    rw [← size_sq p,sq] at hb
    rcases (size_nonneg p).eq_or_lt with he|he
    · exact he.symm.le.trans (size_nonneg f)
    exact le_of_mul_le_mul_left hb he
  simpa only [size_sq] using pow_le_pow_left₀ (size_nonneg p) he 2

theorem test_second (hs : Simple P (part P X univ)) (J : Finset I) (f : G → ℂ) :
    (uniform (Noise I G)).E (fun ω => ‖test P X J ω f‖^2) ≤ energy f := by
  change energy (fun ω => test P X J ω f) ≤ _
  rw [test_energy (hs.part J)]
  exact drop_contract (hs.part J) (hs.part Jᶜ) (by rwa [← part_compl J]) _

theorem test_energy_supported (hs : Simple P (part P X univ)) (hf : Supported P X J f) :
    energy (fun ω => test P X J ω f) = energy f := by
  obtain ⟨r,hr,rfl⟩ := hf
  have hxy := hs
  rw [part_compl J] at hxy
  rw [test_energy (hs.part J),drop_identity (hs.part J) (hs.part Jᶜ) hxy hr,
    tensor_energy (hs.part J) (hs.part Jᶜ) hxy hr (hs.part _).coeff,
    (hs.part _).energy_one,mul_one]

theorem test_abs_le (hs : Simple P (part P X univ)) (J : Finset I) (f : G → ℂ) :
    (uniform (Noise I G)).E (fun ω => ‖test P X J ω f‖) ≤ size f :=
  Real.le_sqrt_of_sq_le (((uniform (Noise I G)).sq_E_le _).trans (test_second hs J f))

theorem test_abs_mul_le (hs : Simple P (part P X univ)) (J K : Finset I) (f h : G → ℂ) :
    (uniform (Noise I G)).E (fun ω => ‖test P X J ω f * test P X K ω h‖) ≤ size f * size h := by
  simp only [norm_mul]
  refine (E_mul_le (fun ω => ‖test P X J ω f‖) (fun ω => ‖test P X K ω h‖)).trans ?_
  exact mul_le_mul (Real.sqrt_le_sqrt (test_second hs J f)) (Real.sqrt_le_sqrt (test_second hs K h))
    (Real.sqrt_nonneg _) (size_nonneg _)

end LogRank.MonoidTest
