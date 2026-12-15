module

public import LogRank.MonoidTest.Coeff

/-!
# Isometry of coefficient multiplication

For irreducible x, y and xy the diagonal resolves the kernel on G × G.
Evaluating and pairing tensor coefficient functions on the diagonal is
therefore the same as evaluating and pairing them on independent
arguments.
-/
@[expose] public section
noncomputable section
namespace LogRank.MonoidTest
open GroupEntropy Entropy Entropy.Law Finset
open scoped Classical ComplexConjugate InnerProductSpace Matrix

variable {G A : Type} [Group G] [Fintype G] [Fintype A] {P : Table G A}
  {x y z f h k l : G → ℂ}

theorem tensor_kernel (hx : Simple P x) (hy : Simple P y) (hxy : Simple P (x*y))
    (s t u v : G) :
    avg (fun g => (kernel x s g * kernel y t g) * (kernel x g u * kernel y g v)) =
      kernel x s u * kernel y t v := by
  let K := fun a b : G × G => kernel x a.1 b.1 * kernel y a.2 b.2
  let d := fun g : G => (g,g)
  have hh : Hermitian K := by
    intro a b
    simp only [K,map_mul,hx.hermitian _ _,hy.hermitian _ _]
  have hr : Reproducing (fun g h => K (d g) (d h)) := by
    simp only [K,d,← kernel_mul]
    exact hxy.reproducing
  have hc (a b : G × G) : K a a = K b b := by simp only [K,kernel_diag]
  exact diagonal_kernel hh (kernel_prod hx.reproducing hy.reproducing) hr hc (s,t) (u,v)

omit [Group G] in
theorem avg_pair (u v : G → G → ℂ) (F : G → ℂ) :
    avg (fun g => (avg (fun s => u s g) * avg (fun t => v t g)) * F g) =
      avg (fun s => avg (fun t => avg (fun g => (u s g * v t g) * F g))) := by
  symm
  conv_lhs =>
    arg 1
    ext s
    rw [avg_comm]
  rw [avg_comm]
  simp only [avg_mul_right,avg_mul_left]

theorem tensor_eval (hx : Simple P x) (hy : Simple P y) (hxy : Simple P (x*y))
    (hf : Coeff x f) (hk : Coeff y k) (u v : G) :
    avg (fun g => (f g * k g) * (kernel x g u * kernel y g v)) = f u * k v := by
  have he (s t : G) :
      avg (fun g => (f s * kernel x s g * (k t * kernel y t g)) *
        (kernel x g u * kernel y g v)) = f s * kernel x s u * (k t * kernel y t v) := by
    rw [mul_mul_mul_comm (f s) _ (k t),← tensor_kernel hx hy hxy s t u v,← avg_mul_left]
    exact avg_congr fun _ => by ring
  have hp := avg_pair (fun s g => f s * kernel x s g) (fun t g => k t * kernel y t g)
    (fun g => kernel x g u * kernel y g v)
  simp only [hf.reproduce,hk.reproduce,he,avg_mul_left (f _ * _),avg_mul_right _ (k v)] at hp
  exact hp

theorem Coeff.mul (hf : Coeff x f) (hk : Coeff y k) (hx : Simple P x) (hy : Simple P y)
    (hxy : Simple P (x*y)) : Coeff (x*y) (f*k) := by
  rw [coeff_iff]
  funext g
  simp only [project,kernel_mul,Pi.mul_apply]
  exact tensor_eval hx hy hxy hf hk _ _

theorem tensor_ip (hx : Simple P x) (hy : Simple P y) (hxy : Simple P (x*y))
    (hf : Coeff x f) (hh : Coeff x h) (hk : Coeff y k) (hl : Coeff y l) :
    ip (f*k) (h*l) = ip f h * ip k l := by
  have he (s t : G) :
      avg (fun g => (conj (f s * kernel x s g) * conj (k t * kernel y t g)) * (h g * l g)) =
        conj (f s) * h s * (conj (k t) * l t) := by
    rw [mul_mul_mul_comm (conj (f s)) _ (conj (k t)),← tensor_eval hx hy hxy hh hl s t,
      ← avg_mul_left]
    exact avg_congr fun g => by rw [map_mul,map_mul,hx.hermitian,hy.hermitian]; ring
  have hp := avg_pair (fun s g => conj (f s * kernel x s g))
    (fun t g => conj (k t * kernel y t g)) (fun g => h g * l g)
  simp only [← conj_avg,hf.reproduce,hk.reproduce] at hp
  rw [show ip (f*k) (h*l) = avg (fun g => (conj (f g) * conj (k g)) * (h g * l g)) by
      simp only [ip,Pi.mul_apply,map_mul],hp]
  simp only [he,avg_mul_left,avg_mul_right,ip]

theorem tensor_energy (hx : Simple P x) (hy : Simple P y) (hxy : Simple P (x*y))
    (hf : Coeff x f) (hk : Coeff y k) : energy (f*k) = energy f * energy k :=
  energy_mul_of_ip (tensor_ip hx hy hxy hf hf hk hk)

theorem tensor_size (hx : Simple P x) (hy : Simple P y) (hxy : Simple P (x*y))
    (hf : Coeff x f) (hk : Coeff y k) : size (f*k) = size f * size k := by
  rw [size,size,size,tensor_energy hx hy hxy hf hk,Real.sqrt_mul (energy_nonneg _)]

theorem ip_kernel (hx : Simple P x) (hf : Coeff x f) (t : G) :
    ip (kernel x t) f = f t := by
  refine Eq.trans (avg_congr fun g => ?_) (hf.reproduce t)
  rw [hx.hermitian,mul_comm]

theorem drop_right (hx : Simple P x) (hy : Simple P y) (hxy : Simple P (x*y))
    (hf : Coeff x f) (hk : Coeff y k) (hl : Coeff y l) :
    project x (f*k*star l) = ip l k • f := by
  funext t
  have he := tensor_ip hx hy hxy (hx.coeff_kernel t) hf hl hk
  rw [ip_kernel hx hf] at he
  rw [Pi.smul_apply,smul_eq_mul,mul_comm (ip l k),← he]
  refine avg_congr fun g => ?_
  simp only [Pi.mul_apply,Pi.star_apply,Complex.star_def,map_mul,hx.hermitian _ _]
  ring

theorem drop_identity (hx : Simple P x) (hy : Simple P y) (hxy : Simple P (x*y))
    (hf : Coeff x f) : project x (f*y*star y) = f := by
  rw [drop_right hx hy hxy hf hy.coeff hy.coeff,hy.unit,one_smul]

theorem cancel_identity (hx : Simple P x) (hy : Simple P y) (hxy : Simple P (x*y))
    (hf : Coeff x f) (hh : Coeff x h) (he : f*y = h*y) : f = h := by
  rw [← drop_identity hx hy hxy hf,he,drop_identity hx hy hxy hh]

def conv (x f k : G → ℂ) (t : G) : ℂ := x 1 * avg fun g => f g * k (g⁻¹*t)

theorem Coeff.conv_right (hf : Coeff x f) : conv x f x = f := by
  funext t
  refine Eq.trans ?_ (hf.reproduce t)
  rw [conv,← avg_mul_left]
  exact avg_congr fun _ => by rw [kernel,mul_left_comm]

theorem Coeff.conv_left (hf : Coeff x f) (hx : Simple P x) : conv x x f = f := by
  funext t
  rw [← congrFun hf.conv_right t, conv, conv]
  congr 1
  refine avg_equiv ((Equiv.inv G).trans (Equiv.mulRight t)) _ _ fun g => ?_
  change _ = f (g⁻¹*t) * x ((g⁻¹*t)⁻¹*t)
  rw [mul_inv_rev,inv_inv,mul_assoc,hx.comm t⁻¹,mul_inv_cancel_right,mul_comm]

theorem conv_separate (hx : Simple P x) (hy : Simple P y) (hxy : Simple P (x*y))
    (hf : Coeff x f) (hh : Coeff x h) (hk : Coeff y k) (hl : Coeff y l) :
    conv (x*y) (f*k) (h*l) = conv x f h * conv y k l := by
  funext t
  have he := tensor_ip hx hy hxy (hh.reflect hx t) hf (hl.reflect hy t) hk
  simp only [ip,Pi.mul_apply,map_mul,starRingEnd_self_apply] at he
  rw [Pi.mul_apply,conv,conv,conv,Pi.mul_apply,mul_mul_mul_comm (x 1)]
  congr 1
  simp_rw [mul_comm (h (_⁻¹*t)),mul_comm (l (_⁻¹*t))] at he
  exact (avg_congr (fun g => mul_comm _ _)).trans he

theorem conv_triple (hx : Simple P x) (hy : Simple P y) (hz : Simple P z)
    (hxy : Simple P (x*y)) (hxyz : Simple P (x*y*z))
    (hf : Coeff x f) (hk : Coeff y k) :
    conv (x*y*z) (f*y*z) (k*x*z) = f*k*z := by
  have h₁ := hf.mul hy.coeff hx hy hxy
  have h₂ := hx.coeff.mul hk hx hy hxy
  rw [mul_comm k x,conv_separate hxy hz hxyz h₁ h₂ hz.coeff hz.coeff,
    conv_separate hx hy hxy hf hx.coeff hy.coeff hk,hf.conv_right,hk.conv_left hy,
    hz.coeff.conv_right]

theorem common_factor (hx : Simple P x) (hy : Simple P y) (hz : Simple P z)
    (hxy : Simple P (x*y)) (hxz : Simple P (x*z)) (hxyz : Simple P (x*y*z))
    (hf : Coeff (x*y) f) (hk : Coeff (x*z) k) (he : f*z = k*y) :
    ∃ r, Coeff x r ∧ f = r*y := by
  let r := project x (k*star z)
  refine ⟨r,hx.project_coeff _,?_⟩
  rw [← drop_identity hxy hz hxyz hf,he]
  funext t
  have h₁ := (hx.coeff_kernel t).mul hz.coeff hx hz hxz
  have ht := tensor_ip hxz hy (by rwa [mul_right_comm]) h₁ hk (hy.coeff_kernel t) hy.coeff
  rw [ip_kernel hy hy.coeff] at ht
  have hr : ip (kernel x t * z) k = r t := by
    refine avg_congr fun g => ?_
    simp only [Pi.mul_apply,Pi.star_apply,Complex.star_def,map_mul,hx.hermitian _ _]
    ring
  rw [hr] at ht
  rw [Pi.mul_apply,← ht]
  refine avg_congr fun g => ?_
  simp only [Pi.mul_apply,Pi.star_apply,Complex.star_def,map_mul,kernel_mul,hx.hermitian _ _,
    hy.hermitian _ _]
  ring

end LogRank.MonoidTest
