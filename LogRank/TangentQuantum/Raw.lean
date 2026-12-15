module
public import LogRank.TangentQuantum.Kernel

/-! An array bound for the kernel and the full operator bound, without naming. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

variable [DecidableEq V] [DecidableEq S] {t : Signal μ V} {s : Signal μ S}
  {u : Signal μ U} {J : Matrix (U × S) V ℝ} {d M b : ℝ} (B : Bands t s d M)


lemma synthesis_inner (s : Signal μ S) (f : S → ℝ) (g : X → ℝ) :
    μ.E (fun x => (∑ j, wave s j x * f j) * g x) = ∑ i, f i * coef s g i := by
  simp only [coef, Finset.sum_mul, E_finset, ← Law.E_mul_left]
  exact sum_congr rfl fun _ _ => μ.E_congr fun _ _ => by ring

lemma synthesis_energy (s : Signal μ S) (f : S → ℝ) :
    μ.E (fun x => (∑ j, wave s j x * f j)^2) ≤ ∑ i, f i ^ 2 := by
  simp only [sq,synthesis_inner]
  refine sum_le_sum fun i _ => ?_
  have hh : coef s (fun x => ∑ j, wave s j x * f j) i =
      if 0 < mass s i then f i else 0 := by
    rw [coef]
    simp only [Finset.mul_sum,E_finset, ← mul_assoc,Law.E_mul_right,wave_orth]
    by_cases h : 0 < mass s i <;> simp [h,ite_mul]
  rw [hh]
  split
  · exact le_rfl
  · rw [mul_zero]
    exact mul_self_nonneg _

lemma Bands.line (u : Signal μ U) {R : ℝ} (h : Op (B.bridge u) R) (g : X → ℝ) :
    μ.E (fun x => ∑ a, (μ.E (fun y => B.kernel u a x y * g y))^2) ≤
      R^2 * μ.E (fun x => g x ^2) := by
  have h₁ := h.transpose.quad (coef t g)
  rw [dot_sq, Fintype.sum_prod_type, dot_sq] at h₁
  simp only [kernel_coef, E_finset]
  refine (sum_le_sum fun a _ => synthesis_energy s
    (fun j => ((B.bridge u)ᵀ *ᵥ coef t g) (a,j))).trans ?_
  exact h₁.trans (mul_le_mul_of_nonneg_left (bessel t g) (sq_nonneg _))

omit [Fintype Y] in
lemma Bands.one_field (u : Signal μ U) {R : ℝ} (h : Op (B.bridge u) R)
    (g : X → Y → ℝ) (v : Y) :
    μ.E (fun x => ∑ a, (TangentQuantum.action (B.operator u) g x (a,v))^2) ≤
      (1000 * √d)^2 * (R^2 * μ.E (fun x => g x v ^2)) := by
  let f (j : S) (x : X) := s.v x j * g x v
  let H (x : X) (a : U) (j : S) := μ.E fun y => B.kernel u a x y * f j y
  have h₁ (x : X) (hx : 0 < μ x) (a : U) :
      TangentQuantum.action (B.operator u) g x (a,v) ^ 2 ≤
      (1000 * √d)^2 * ∑ j, H x a j ^2 := by
    rw [B.action_sum, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    change (s.v x ⬝ᵥ H x a)^2 ≤ _
    simpa only [s.unit x hx, one_mul, dot_sq] using dot_cs (s.v x) (H x a)
  refine (μ.E_mono fun x hx => sum_le_sum fun a _ => h₁ x hx a).trans ?_
  simp only [← Finset.mul_sum, Law.E_mul_left, E_finset]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [sum_comm]
  have h₂ := sum_le_sum (s := univ) fun j _ => B.line u h (f j)
  rw [← Finset.mul_sum, ← E_finset, ← E_finset] at h₂
  refine le_trans ?_ (h₂.trans_eq ?_)
  · simp only [H,E_finset,le_refl]
  · congr 1
    exact μ.E_congr fun x hx => by
      simp only [f, mul_pow, ← Finset.sum_mul,← dot_sq,s.unit x hx,one_mul]

lemma Bands.raw_bound (hd : 0 < d) (hm : 0 < M) (h : Lift t s u J) (hj : Op J (b^2))
    (g : X → Y → ℝ) :
    rms μ (TangentQuantum.action (B.operator u) g) ≤
      1000 * b^2 * √M * rms μ g := by
  have hp := rms_nn μ g
  apply le_of_sq_le_sq _ (by positivity)
  rw [rms_dot, mul_pow _ (rms μ g),rms_dot]
  have h₁ := sum_le_sum (s := univ) fun v _ => B.one_field u (B.bridge_op hd hm h hj) g v
  simp only [← Finset.mul_sum,← E_finset] at h₁
  refine le_trans ?_ (h₁.trans_eq ?_)
  · exact le_of_eq (μ.E_congr fun x _ => by rw [dot_sq,Fintype.sum_prod_type,sum_comm])
  · simp only [← dot_sq]
    rw [mul_pow (1000:ℝ),Real.sq_sqrt hd.le,mul_pow (√(M/d)),Real.sq_sqrt (by positivity),
      mul_pow _ (√M),Real.sq_sqrt hm.le]
    field_simp

end LogRank.TangentQuantum
