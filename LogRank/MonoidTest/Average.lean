module

public import LogRank.Heat.Basic
public import LogRank.GroupFourier.Orthogonal

/-!
# Uniform complex averages and coefficient energy

All scalar tests use uniform probability on finite sets. We keep
the complex average explicit to allow arbitrary finite reindexing.
-/
@[expose] public section
noncomputable section
namespace LogRank.MonoidTest
open GroupEntropy Entropy Entropy.Law Finset
open scoped Classical ComplexConjugate InnerProductSpace Matrix

variable {S T : Type} [Fintype S] [Fintype T]

def avg (f : S → ℂ) : ℂ := (Fintype.card S : ℂ)⁻¹ * ∑ s, f s

theorem avg_congr {f h : S → ℂ} (he : ∀ s, f s = h s) : avg f = avg h :=
  congrArg avg (funext he)

theorem avg_equiv (e : S ≃ T) (f : S → ℂ) (h : T → ℂ) (he : ∀ s, f s = h (e s)) :
    avg f = avg h := by
  rw [avg,avg,Fintype.sum_equiv e f h he,Fintype.card_congr e]

theorem avg_comm (f : S → T → ℂ) :
    avg (fun s => avg (f s)) = avg (fun t => avg (fun s => f s t)) := by
  simp only [avg,← mul_sum]
  rw [sum_comm,mul_left_comm]

theorem avg_prod (f : S × T → ℂ) : avg f = avg (fun s => avg fun t => f (s,t)) := by
  simp only [avg,Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type,← mul_sum,
    mul_inv,mul_assoc]

theorem avg_add (f h : S → ℂ) :
    avg (fun s => f s + h s) = avg f + avg h := by
  rw [avg,avg,avg,sum_add_distrib,mul_add]

theorem avg_sub (f h : S → ℂ) :
    avg (fun s => f s - h s) = avg f - avg h := by
  rw [avg,avg,avg,sum_sub_distrib,mul_sub]

theorem avg_mul_left (c : ℂ) (f : S → ℂ) :
    avg (fun s => c * f s) = c * avg f := by
  rw [avg,avg,← mul_sum,mul_left_comm]

theorem avg_mul_right (f : S → ℂ) (c : ℂ) :
    avg (fun s => f s * c) = avg f * c := by
  rw [avg,avg,← sum_mul,mul_assoc]

theorem avg_sum {I : Type} (u : Finset I) (f : I → S → ℂ) :
    avg (fun s => ∑ i ∈ u, f i s) = ∑ i ∈ u, avg (f i) := by
  simp only [avg,← mul_sum]
  rw [sum_comm]

theorem conj_avg (f : S → ℂ) : conj (avg f) = avg (fun s => conj (f s)) := by
  rw [avg,avg,map_mul,map_inv₀,map_natCast,map_sum]

theorem avg_zero : avg (fun _ : S => 0) = 0 := by simp [avg]

variable [Nonempty S]

@[simp] theorem avg_const (c : ℂ) : avg (fun _ : S => c) = c := by
  simp [avg,Fintype.card_ne_zero]

theorem avg_real (f : S → ℝ) : avg (fun s => (f s:ℂ)) = ((uniform S).E f : ℂ) := by
  rw [avg,uniform_E,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_natCast,div_eq_inv_mul]

theorem norm_avg_le (f : S → ℂ) : ‖avg f‖ ≤ (uniform S).E fun s => ‖f s‖ := by
  rw [avg,norm_mul,norm_inv,Complex.norm_natCast,uniform_E,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

def ip (f h : S → ℂ) : ℂ := avg fun s => conj (f s) * h s

def energy (f : S → ℂ) : ℝ := (uniform S).E fun s => ‖f s‖^2

def size (f : S → ℂ) : ℝ := Real.sqrt (energy f)

@[simp] theorem energy_nonneg (f : S → ℂ) : 0 ≤ energy f :=
  (uniform S).E_nonneg fun _ => sq_nonneg _

@[simp] theorem size_nonneg (f : S → ℂ) : 0 ≤ size f := Real.sqrt_nonneg _

@[simp] theorem size_sq (f : S → ℂ) : size f ^ 2 = energy f := Real.sq_sqrt (energy_nonneg f)

@[simp] theorem ip_self (f : S → ℂ) : ip f f = (energy f:ℂ) := by
  rw [ip,energy,← avg_real]
  exact avg_congr fun s => by rw [Complex.ofReal_pow,Complex.conj_mul']

omit [Nonempty S] in
theorem ip_symm (f h : S → ℂ) : conj (ip f h) = ip h f := by
  rw [ip,ip,conj_avg]
  exact avg_congr fun s => by rw [map_mul,starRingEnd_self_apply,mul_comm]

theorem E_mul_sq_le (f h : S → ℝ) :
    ((uniform S).E fun s => f s * h s)^2 ≤
      ((uniform S).E fun s => f s^2) * ((uniform S).E fun s => h s^2) := by
  simp only [uniform_E, div_pow, div_mul_div_comm, sq (Fintype.card S:ℝ)]
  exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq _ f h) (by positivity)

theorem E_mul_le (f h : S → ℝ) :
    ((uniform S).E fun s => f s * h s) ≤
      Real.sqrt ((uniform S).E fun s => f s^2) *
        Real.sqrt ((uniform S).E fun s => h s^2) := by
  rw [← Real.sqrt_mul ((uniform S).E_nonneg (fun _ => sq_nonneg _))]
  exact Real.le_sqrt_of_sq_le (E_mul_sq_le f h)

theorem norm_ip_le (f h : S → ℂ) : ‖ip f h‖ ≤ size f * size h := by
  refine (norm_avg_le _).trans ?_
  simp only [norm_mul,RCLike.norm_conj]
  exact E_mul_le (fun s => ‖f s‖) (fun s => ‖h s‖)

theorem E_zero {f : S → ℝ} (hf : ∀ s, 0 ≤ f s)
    (h : (uniform S).E f = 0) (s : S) : f s = 0 := by
  rw [uniform_E,div_eq_zero_iff] at h
  exact (sum_eq_zero_iff_of_nonneg (fun i _ => hf i)).mp
    (h.resolve_right (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) s (mem_univ _)

theorem energy_zero_iff (f : S → ℂ) : energy f = 0 ↔ f = 0 := by
  constructor
  · intro h
    ext s
    have hh := E_zero (f := fun s => ‖f s‖^2) (fun _ => sq_nonneg _) h s
    simpa using hh
  rintro rfl
  simp [energy]

theorem energy_congr {f h : S → ℂ} (he : ip f f = ip h h) : energy f = energy h := by
  rw [ip_self,ip_self] at he
  exact Complex.ofReal_injective he

theorem energy_mul_of_ip {f h : S → ℂ} (he : ip (f*h) (f*h) = ip f f * ip h h) :
    energy (f*h) = energy f * energy h := by
  rw [ip_self,ip_self,ip_self,← Complex.ofReal_mul] at he
  exact Complex.ofReal_injective he

end LogRank.MonoidTest
