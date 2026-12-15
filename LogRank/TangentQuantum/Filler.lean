module
public import LogRank.TangentQuantum.Three

/-! Adjoining one norm coordinate preserves scalar concentration at reduced rate. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


def First (μ : Law X) (K e : ℝ) (f : X → Y → ℝ) : Prop :=
  ∀ y, vnorm y ≤ 1 → Tails μ K e (fun x => f x ⬝ᵥ y)

def firstUnit (Y : Type) : Option Y → ℝ
  | none => 1
  | some _ => 0

def radius (n : ℝ) : ℝ := √(1 - n/4)

def filled (y : Y → ℝ) : Option Y → ℝ :=
  (1/2:ℝ) • (push some *ᵥ y) + radius (y ⬝ᵥ y) • firstUnit Y

lemma firstUnit_norm (Y : Type) [Fintype Y] : vnorm (firstUnit Y) = 1 := by
  simp [firstUnit, vnorm, dotProduct, Fintype.sum_option]

lemma radius_sq {n : ℝ} (hn : n ≤ 1) : radius n ^ 2 = 1 - n/4 :=
  Real.sq_sqrt (by linarith)

lemma radius_lower {n : ℝ} (hn : n ≤ 1) : 1/2 ≤ radius n :=
  (Real.le_sqrt (by norm_num) (by linarith)).mpr (by nlinarith)

lemma radius_upper {n : ℝ} (hn : 0 ≤ n) : radius n ≤ 1 :=
  Real.sqrt_le_iff.mpr ⟨zero_le_one, by nlinarith⟩

lemma radius_close {n m : ℝ} (hn : n ≤ 1) (hm : m ≤ 1) :
    |radius n - radius m| ≤ |n-m| := by
  have ht : 1 ≤ radius n + radius m := by linarith [radius_lower hn,radius_lower hm]
  have h := le_mul_of_one_le_right (abs_nonneg (radius n - radius m)) ht
  rw [← abs_of_nonneg (by linarith : 0 ≤ radius n + radius m), ← abs_mul] at h
  rw [show (radius n - radius m) * (radius n + radius m) =
    radius n ^ 2 - radius m ^ 2 by ring, radius_sq hn, radius_sq hm,
    show 1 - n / 4 - (1 - m / 4) = -(n-m)/4 by ring,
    abs_div, abs_neg, abs_of_pos (by norm_num : (0:ℝ)<4)] at h
  linarith [abs_nonneg (n-m)]

lemma filled_some (y : Y → ℝ) (i : Y) : filled y (some i) = y i / 2 := by
  simp [filled,firstUnit,push,mulVec,dotProduct]
  ring

lemma filled_none (y : Y → ℝ) : filled y none = radius (y ⬝ᵥ y) := by
  simp [filled,firstUnit,push,mulVec,dotProduct]

lemma filled_dot {y : Y → ℝ} (hy : vnorm y ≤ 1) : filled y ⬝ᵥ filled y = 1 := by
  have hh := (vnorm_iff zero_le_one).mp hy
  rw [one_pow] at hh
  rw [dot_sq, Fintype.sum_option, filled_none, radius_sq hh]
  simp only [filled_some, div_pow, ← Finset.sum_div, ← dot_sq]
  ring

def complete {f : X → Y → ℝ} (h : Bdd μ f 1) : Signal μ (Option Y) :=
  ⟨fun x => filled (f x), fun _ hx => filled_dot (h _ hx)⟩

lemma complete_decode {f : X → Y → ℝ} (h : Bdd μ f 1) (x : X) :
    (push some)ᵀ *ᵥ (complete h).v x = (1/2 : ℝ) • f x := by
  ext y
  simp only [push_tr_apply, complete, filled_some, Pi.smul_apply, smul_eq_mul]
  ring

lemma filled_quad {F : Mat (Option Y)} (hf : Fᵀ = F) (y : Y → ℝ) :
    PowersEntropy.quad F (filled y) =
      PowersEntropy.quad ((push some)ᵀ * F * push some) y / 4 +
        radius (y ⬝ᵥ y) * (y ⬝ᵥ ((push some)ᵀ *ᵥ (F *ᵥ firstUnit Y))) +
        radius (y ⬝ᵥ y)^2 * PowersEntropy.quad F (firstUnit Y) := by
  let p := push some *ᵥ y
  let q := firstUnit Y
  have he : q ⬝ᵥ F *ᵥ p = p ⬝ᵥ F *ᵥ q := by
    rw [mv_dot F p q,hf,dotProduct_comm]
  rw [quad_compress, filled]
  simp only [PowersEntropy.quad, mulVec_add, Matrix.mulVec_smul,
    add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [he, mv_dot (push some)ᵀ y (F *ᵥ q), transpose_transpose]
  ring

lemma filled_estimate {q p a b n m c : ℝ} (hn : n ≤ 1) (hm : m ≤ 1) (hm' : 0 ≤ m)
    (ha : |a| ≤ 1) (hc : |c| ≤ 1) :
    |q/4 + radius n * a + radius n^2 * c -
      (p/4 + radius m * b + radius m^2 * c)| ≤
      4 * (|q-p| + |a-b| + |n-m|) := by
  rw [radius_sq hn, radius_sq hm]
  have h₁ : |(radius n-radius m) * a| ≤ |n-m| := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) ha).trans (radius_close hn hm)
  have h₂ : |radius m * (a-b)| ≤ |a-b| := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ radius m from Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (radius_upper hm')
  have h₃ : |(n-m) * c| ≤ |n-m| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hc
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith only [h₁,h₂,h₃, le_abs_self (q-p), neg_le_abs (q-p),
    abs_nonneg (q-p), abs_nonneg (a-b), abs_nonneg (n-m)]

lemma complete_scalar [DecidableEq Y] {f : X → Y → ℝ} {K e : ℝ}
    (hk : 2 ≤ K) (he : 0 < e) (hs : 25000/e ≤ log K) (h : Bdd μ f 1)
    (h₁ : Scalar μ K e f) (h₂ : First μ K e f)
    {F : Mat (Option Y)} (hf : Contractive F) :
    Tails μ K (e/4) (fun x => PowersEntropy.quad F ((complete h).v x)) := by
  let B := push (some : Y → Option Y)
  let y := Bᵀ *ᵥ (F *ᵥ firstUnit Y)
  let q := fun x => PowersEntropy.quad (Bᵀ * F * B) (f x)
  let a := fun x => f x ⬝ᵥ y
  let n := fun x => f x ⬝ᵥ f x
  let c := PowersEntropy.quad F (firstUnit Y)
  have hB : Op B 1 := Op.push (Option.some_injective Y)
  have hF := Op.of_small (effect_norm hf)
  have hc : |c| ≤ 1 := by
    simpa only [c, ← vnorm_sq, firstUnit_norm, one_pow] using contract_quad hF.small (firstUnit Y)
  have hy : vnorm y ≤ 1 := by
    simpa only [firstUnit_norm,mul_one,y,mulVec_mulVec] using
      (hB.transpose.on_left hF).apply (firstUnit Y)
  have hQ := (hB.transpose.on_left hF).on_right hB
  have hn : ∀ x, 0 < μ x → n x ≤ 1 :=
    fun x hx => (vnorm_iff zero_le_one).mp (h x hx) |>.trans_eq (one_pow _)
  have hm : μ.E n ≤ 1 := μ.E_le_of_forall_le hn
  have ha : ∀ x, 0 < μ x → |a x| ≤ 1 :=
    fun x hx => (dot_bound _ _).trans ((mul_le_of_le_one_right (vnorm_nn _) hy).trans (h _ hx))
  have ht : Tails μ K e n := by
    simpa only [quad_one,n] using h₁ _ (Op.one Y).small
  let c' := μ.E q/4 + radius (μ.E n) * μ.E a + radius (μ.E n)^2 * c
  refine three_tails hk he hs (c := c') (h₁ _ hQ.small) (h₂ _ hy) ht ?_ ?_ ?_ ?_
  · exact fun x hx => (contract_quad hQ.small _).trans ((hn x hx).trans (by norm_num))
  · exact fun x hx => (ha x hx).trans (by norm_num)
  · intro x hx
    rw [abs_of_nonneg (dot_nn _)]
    exact (hn x hx).trans (by norm_num)
  · intro x hx
    change |PowersEntropy.quad F (filled (f x)) - _| ≤ _
    rw [filled_quad (symm_of_psd hf.1)]
    exact filled_estimate (hn x hx) hm (μ.E_nonneg fun _ => dot_nn _) (ha x hx) hc

lemma complete_cap [DecidableEq Y] {f : X → Y → ℝ} {K e : ℝ}
    (hk : 2 ≤ K) (he : 0 < e) (hs : 25000/e ≤ log K) (h : Bdd μ f 1)
    (h₁ : Scalar μ K e f) (h₂ : First μ K e f) :
    (complete h).ensemble.Cap 2 1 (K^(e/4)) := by
  intro F hf t ht
  have hh := complete_scalar hk he hs h h₁ h₂ hf t ht
  rw [neg_one_mul]
  refine le_trans (prob_mono_on ?_) hh
  intro x _ hx
  exact (lt_sub_iff_add_lt'.mpr hx).trans_le (le_abs_self _)

end LogRank.TangentQuantum
