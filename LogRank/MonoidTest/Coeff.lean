module

public import LogRank.MonoidTest.Kernel

/-!
# Coefficient spaces as scalar functions

The normalized Hilbert--Schmidt geometry of an irreducible matrix
algebra is the ordinary uniform L² geometry of its coefficient
functions. The reproducing kernel is the translated character
multiplied by its degree. There are no choices of intertwiners.
-/
@[expose] public section
noncomputable section
namespace LogRank.MonoidTest
open GroupEntropy Entropy Entropy.Law Finset
open scoped Classical ComplexConjugate InnerProductSpace Matrix

variable {G A : Type} [Group G] [Fintype G] [Fintype A] {P : Table G A}
  {x y z f h k l : G → ℂ}

def Simple (P : Table G A) (x : G → ℂ) : Prop := ∃ a, x = P.chi a

def Coeff (x f : G → ℂ) : Prop :=
  ∀ t : G, f t = x 1 / (Fintype.card G:ℂ) * ∑ g : G, f g * x (g⁻¹*t)

def kernel (x : G → ℂ) (s t : G) : ℂ := x 1 * x (s⁻¹*t)

def project (x f : G → ℂ) (t : G) : ℂ := avg fun g => f g * kernel x g t

theorem coeff_iff : Coeff x f ↔ project x f = f := by
  have he (t : G) : project x f t = x 1 / (Fintype.card G:ℂ) * ∑ g : G, f g * x (g⁻¹*t) := by
    simp only [project,avg,kernel,mul_left_comm (f _),← mul_sum]
    ring
  simp only [Coeff,funext_iff,he,eq_comm]

theorem Coeff.reproduce (hf : Coeff x f) (t : G) :
    avg (fun g => f g * kernel x g t) = f t := congrFun (coeff_iff.mp hf) t

theorem component_eq (P : Table G A) (a : A) (f : G → ℂ) :
    P.component a f = project (P.chi a) f := by
  ext g
  rw [P.component_formula]
  simp only [project,avg,kernel,P.chi_one]
  rw [div_eq_inv_mul,mul_assoc]
  congr 1
  rw [mul_sum]
  exact sum_congr rfl fun t _ => by
    rw [show P.chi a (g*t⁻¹) = P.chi a (t⁻¹*g) from (P.rep a).chi_mul_comm _ _]
    ring

theorem coeff_iff_component (P : Table G A) (a : A) (f : G → ℂ) :
    Coeff (P.chi a) f ↔ P.component a f = f := by rw [coeff_iff,component_eq]

theorem coeff_expand (P : Table G A) (a : A) (v : P.Space a) :
    Coeff (P.chi a) (P.expand a v) := by
  rw [coeff_iff_component,P.component_apply,P.hat_expand]

theorem coeff_zero (x : G → ℂ) : Coeff x 0 := by simp [Coeff]

theorem Coeff.smul (hf : Coeff x f) (c : ℂ) : Coeff x (c • f) := by
  rw [coeff_iff]
  ext t
  simp only [project,Pi.smul_apply,smul_eq_mul,mul_assoc,avg_mul_left,hf.reproduce]

theorem Coeff.add (hf : Coeff x f) (hh : Coeff x h) : Coeff x (f+h) := by
  rw [coeff_iff]
  ext t
  simp only [project,Pi.add_apply,add_mul,avg_add,hf.reproduce,hh.reproduce]

theorem coeff_sum {I : Type} (s : Finset I) (F : I → G → ℂ)
    (hf : ∀ i ∈ s, Coeff x (F i)) : Coeff x (∑ i ∈ s, F i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact coeff_zero _
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (hf _ (mem_insert_self ..)).add (ih (fun j hj => hf j (mem_insert_of_mem hj)))

theorem normalized_expand (P : Table G A) (a : A) (u v : P.Space a) :
    ip ((P.dim a:ℂ) • P.expand a u) ((P.dim a:ℂ) • P.expand a v) = ⟪u,v⟫_ℂ := by
  simp only [ip,avg,Pi.smul_apply,smul_eq_mul,map_mul,map_natCast,
    mul_mul_mul_comm (P.dim a:ℂ) _ (P.dim a:ℂ),← mul_sum]
  rw [P.expand_inner]
  have he := P.dim_ne a
  have hg : (Fintype.card G:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

theorem energy_expand (P : Table G A) (a : A) (v : P.Space a) :
    energy ((P.dim a:ℂ) • P.expand a v) = ‖v‖^2 := by
  have h := normalized_expand P a v v
  rw [ip_self,inner_self_eq_norm_sq_to_K] at h
  exact Complex.ofReal_injective (h.trans (Complex.ofReal_pow _ _).symm)

theorem simple_chi (P : Table G A) (a : A) : Simple P (P.chi a) := ⟨a,rfl⟩

theorem simple_one (P : Table G A) : Simple P 1 := ⟨P.triv,funext fun g => (P.chi_triv g).symm⟩

theorem Simple.ne_zero (hx : Simple P x) : x 1 ≠ 0 := by
  obtain ⟨a,rfl⟩ := hx
  rw [P.chi_one]
  exact P.dim_ne _

theorem Simple.comm (hx : Simple P x) (s t : G) : x (s*t) = x (t*s) := by
  obtain ⟨a,rfl⟩ := hx
  exact (P.rep a).chi_mul_comm _ _

theorem Simple.conj (hx : Simple P x) (s : G) : conj (x s) = x s⁻¹ := by
  obtain ⟨a,rfl⟩ := hx
  exact ((P.rep a).chi_inv _).symm

theorem Simple.hermitian (hx : Simple P x) : Hermitian (kernel x) := by
  intro s t
  rw [kernel,kernel,map_mul,hx.conj,hx.conj,inv_one,mul_inv_rev,inv_inv]

theorem Simple.coeff_translate (hx : Simple P x) (s : G) :
    Coeff x (fun t => x (s⁻¹*t)) := by
  obtain ⟨a,rfl⟩ := hx
  have he : (fun t => P.chi a (s⁻¹*t)) = (P.dim a:ℂ) • P.expand a (P.feat a s) := by
    funext t
    rw [Pi.smul_apply,smul_eq_mul,P.expand_apply,P.feat_inner,Table.theta,
      mul_div_cancel₀ _ (P.dim_ne a)]
    exact (P.rep a).chi_mul_comm _ _
  rw [he]
  exact (coeff_expand _ _ _).smul _

theorem Simple.coeff (hx : Simple P x) : Coeff x x := by
  simpa using hx.coeff_translate 1

theorem Simple.coeff_kernel (hx : Simple P x) (s : G) : Coeff x (kernel x s) :=
  (hx.coeff_translate s).smul (x 1)

theorem Simple.reproducing (hx : Simple P x) : Reproducing (kernel x) :=
  fun s t => (hx.coeff_kernel s).reproduce t

theorem Simple.project_coeff (hx : Simple P x) (f : G → ℂ) : Coeff x (project x f) := by
  obtain ⟨a,rfl⟩ := hx
  rw [← component_eq,P.component_apply]
  exact coeff_expand _ _ _

theorem Simple.unit (hx : Simple P x) : ip x x = 1 := by
  obtain ⟨a,rfl⟩ := hx
  have he := P.orth a a
  rw [ite_eq_left rfl] at he
  have hg : (Fintype.card G:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [ip,avg]
  rw [show ∑ g, conj (P.chi a g) * P.chi a g = (Fintype.card G:ℂ) from
    (sum_congr rfl fun _ _ => mul_comm _ _).trans he,inv_mul_cancel₀ hg]

theorem Simple.energy_one (hx : Simple P x) : energy x = 1 := by
  have h := hx.unit
  rw [ip_self] at h
  exact Complex.ofReal_injective (h.trans Complex.ofReal_one.symm)

omit [Fintype G] in
@[simp] theorem kernel_diag (x : G → ℂ) (s : G) : kernel x s s = x 1 * x 1 := by
  rw [kernel,inv_mul_cancel]

omit [Fintype G] in
theorem kernel_mul (x y : G → ℂ) (s t : G) :
    kernel (x*y) s t = kernel x s t * kernel y s t := by
  simp only [kernel,Pi.mul_apply]
  ring

theorem Coeff.shift (hf : Coeff x f) (t : G) : Coeff x (fun g => f (t*g)) := by
  intro s
  dsimp only
  rw [hf (t*s)]
  congr 1
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft t) _ _ fun g => ?_
  change _ = f (t*g) * x ((t*g)⁻¹*(t*s))
  rw [mul_inv_rev,mul_assoc,inv_mul_cancel_left]

theorem Coeff.reflect (hf : Coeff x f) (hx : Simple P x) (t : G) :
    Coeff x (fun g => conj (f (g⁻¹*t))) := by
  intro s
  dsimp only
  rw [hf (s⁻¹*t),map_mul,map_div₀,map_natCast,hx.conj,inv_one,map_sum]
  congr 1
  symm
  refine Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulRight t)) _ _ fun g => ?_
  change _ = conj (f (g⁻¹*t) * x ((g⁻¹*t)⁻¹*(s⁻¹*t)))
  rw [map_mul,hx.conj,mul_inv_rev,mul_inv_rev,inv_inv,inv_inv,mul_assoc,← mul_assoc s]
  rw [hx.comm t⁻¹,mul_inv_cancel_right,hx.comm]

theorem Simple.project_adjoint (hx : Simple P x) (f h : G → ℂ) :
    ip (project x f) h = ip f (project x h) := by
  simp only [ip,project,conj_avg,← avg_mul_left,← avg_mul_right]
  rw [avg_comm]
  exact avg_congr fun s => avg_congr fun t => by rw [map_mul,hx.hermitian]; ring

theorem Simple.projection_energy (hx : Simple P x) (f : G → ℂ) :
    ip (project x f) f = (energy (project x f):ℂ) := by
  rw [← ip_self,← hx.project_adjoint (project x f) f,coeff_iff.mp (hx.project_coeff f)]

end LogRank.MonoidTest
