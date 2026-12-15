module

public import LogRank.MonoidTest.Average

/-!
# Reproducing kernels on a diagonal

Let a finite orthogonal projection have a kernel with constant diagonal.
If its restriction to a sampling map is again a projection kernel, the
samples already resolve the full projection. The difference is itself
a Hermitian projection and its trace vanishes.

In the tensor application the sampling map is the diagonal of the
group. Irreducibility of the product character supplies precisely the
projection identity on that diagonal.
-/
@[expose] public section
noncomputable section
namespace LogRank.MonoidTest
open GroupEntropy Entropy Entropy.Law Finset
open scoped Classical ComplexConjugate InnerProductSpace Matrix

variable {S T : Type} [Fintype S] [Fintype T]

def Hermitian (K : S → S → ℂ) : Prop := ∀ s t, conj (K s t) = K t s

def Reproducing (K : S → S → ℂ) : Prop :=
  ∀ s t, avg (fun x => K s x * K x t) = K s t

theorem kernel_zero [Nonempty S] (K : S → S → ℂ) (h : Hermitian K) (hr : Reproducing K)
    (ht : avg (fun s => K s s) = 0) (s t : S) : K s t = 0 := by
  have he (x : S) : K x x = (energy (K x) : ℂ) := by
    rw [← ip_self,← hr x x,ip]
    exact avg_congr fun y => by rw [h,mul_comm]
  have hz : (uniform S).E (fun x => energy (K x)) = 0 := by
    simp only [he,avg_real,Complex.ofReal_eq_zero] at ht
    exact ht
  have hk := (energy_zero_iff _).mp (E_zero (fun x => energy_nonneg (K x)) hz s)
  exact congrFun hk t

def sampled (K : S → S → ℂ) (d : T → S) (s t : S) : ℂ :=
  avg fun x => K s (d x) * K (d x) t

omit [Fintype S] in
theorem sampled_hermitian {K : S → S → ℂ} (d : T → S) (h : Hermitian K) :
    Hermitian (sampled K d) := by
  intro s t
  rw [sampled,sampled,conj_avg]
  exact avg_congr fun x => by rw [map_mul,h,h,mul_comm]

theorem sampled_right {K : S → S → ℂ} (d : T → S) (h : Reproducing K) (s t : S) :
    avg (fun x => K s x * sampled K d x t) = sampled K d s t := by
  simp only [sampled,← avg_mul_left]
  rw [avg_comm]
  exact avg_congr fun y => by simp only [← mul_assoc,avg_mul_right,h s (d y)]

theorem sampled_left {K : S → S → ℂ} (d : T → S) (h : Reproducing K) (s t : S) :
    avg (fun x => sampled K d s x * K x t) = sampled K d s t := by
  simp only [sampled,← avg_mul_right]
  rw [avg_comm]
  exact avg_congr fun y => by simp only [mul_assoc,avg_mul_left,h (d y) t]

theorem sampled_square {K : S → S → ℂ} {d : T → S}
    (h : Reproducing K) (s t : S) :
    avg (fun x => sampled K d s x * sampled K d x t) =
      avg (fun y => K s (d y) * sampled K d (d y) t) := by
  calc
    _ = avg (fun y => K s (d y) * sampled K d (d y) t) := by
      conv_lhs =>
        arg 1
        ext x
        lhs
        rw [sampled]
      simp only [← avg_mul_right]
      rw [avg_comm]
      exact avg_congr fun y => by
        simp only [mul_assoc,avg_mul_left,sampled_right d h]

theorem sampled_column [Nonempty S] {K : S → S → ℂ} {d : T → S}
    (hh : Hermitian K) (h : Reproducing K) (hd : Reproducing (fun x y => K (d x) (d y)))
    (y : T) : sampled K d (d y) = K (d y) := by
  have he (i j : T) : sampled K d (d i) (d j) = K (d i) (d j) := hd i j
  rw [← sub_eq_zero,← energy_zero_iff,← Complex.ofReal_eq_zero,← ip_self,ip]
  conv_lhs => arg 1; ext x; rw [mul_comm]
  simp only [Pi.sub_apply,map_sub,hh (d y) _,sampled_hermitian d hh (d y) _,
    sub_mul,mul_sub,avg_sub,sampled_left d h,sampled_right d h,h (d y) (d y),he]
  have hs : avg (fun x => sampled K d (d y) x * sampled K d x (d y)) = K (d y) (d y) := by
    rw [sampled_square h]
    simp only [he]
    exact hd y y
  simp only [hs,sub_self]

theorem sampled_reproducing [Nonempty S] {K : S → S → ℂ} {d : T → S}
    (hh : Hermitian K) (h : Reproducing K) (hd : Reproducing (fun x y => K (d x) (d y))) :
    Reproducing (sampled K d) := by
  intro s t
  rw [sampled_square h]
  simp only [sampled_column hh h hd]
  rfl

theorem diagonal_kernel [Nonempty S] [Nonempty T] {K : S → S → ℂ} {d : T → S}
    (hh : Hermitian K) (h : Reproducing K) (hd : Reproducing (fun x y => K (d x) (d y)))
    (hc : ∀ s t, K s s = K t t) (s t : S) : sampled K d s t = K s t := by
  let D := fun a b => K a b - sampled K d a b
  have h₁ : Hermitian D := by
    intro a b
    simp only [D,map_sub,hh a b,sampled_hermitian d hh a b]
  have h₂ : Reproducing D := by
    intro a b
    simp only [D,sub_mul,mul_sub,avg_sub,h a b,sampled_right d h,
      sampled_left d h,sampled_reproducing hh h hd a b,sub_self,sub_zero]
  have h₃ : avg (fun a => D a a) = 0 := by
    simp only [D,avg_sub,sampled]
    rw [avg_comm (fun a y => K a (d y) * K (d y) a)]
    have he (y : T) : avg (fun a => K a (d y) * K (d y) a) = K s s :=
      (avg_congr fun a => mul_comm _ _).trans ((h (d y) (d y)).trans (hc _ _))
    rw [sub_eq_zero]
    exact (avg_congr (fun a => hc a s)).trans ((avg_const _).trans
      ((avg_congr he).trans (avg_const _)).symm)
  exact (sub_eq_zero.mp (kernel_zero D h₁ h₂ h₃ s t)).symm

theorem avg_prod_mul (f : S → ℂ) (g : T → ℂ) :
    avg (fun u : S × T => f u.1 * g u.2) = avg f * avg g := by
  rw [avg_prod]
  simp only [avg_mul_left,avg_mul_right]

theorem kernel_prod {K : S → S → ℂ} {L : T → T → ℂ}
    (h : Reproducing K) (k : Reproducing L) :
    Reproducing (fun s t : S × T => K s.1 t.1 * L s.2 t.2) := by
  intro s t
  simp only
  rw [← h s.1 t.1,← k s.2 t.2,← avg_prod_mul]
  exact avg_congr fun _ => mul_mul_mul_comm _ _ _ _

end LogRank.MonoidTest
