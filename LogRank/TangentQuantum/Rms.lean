module
public import LogRank.TangentQuantum.Spec

/-! Weighted real fields as Euclidean vectors. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

def flatten (μ : Law X) (h : X → Y → ℝ) (i : X × Y) : ℝ := √(μ i.1) * h i.1 i.2

lemma flatten_dot (μ : Law X) (h g : X → Y → ℝ) :
    flatten μ h ⬝ᵥ flatten μ g = μ.E fun x => h x ⬝ᵥ g x := by
  simp only [flatten, dotProduct, Fintype.sum_prod_type, Law.E, Finset.mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
  rw [mul_mul_mul_comm, Real.mul_self_sqrt (μ.nn x)]

lemma rms_eq (μ : Law X) (h : X → Y → ℝ) :
    rms μ h = vnorm (flatten μ h) := by
  simp only [rms, vnorm_sq]
  rw [vnorm, flatten_dot]

lemma rms_nn (μ : Law X) (h : X → Y → ℝ) : 0 ≤ rms μ h := Real.sqrt_nonneg _

lemma rms_sq (μ : Law X) (h : X → Y → ℝ) :
    rms μ h ^ 2 = μ.E (fun x => vnorm (h x)^2) := sq_sqrt (μ.E_nonneg fun _ => sq_nonneg _)

lemma rms_dot (μ : Law X) (h : X → Y → ℝ) :
    rms μ h ^ 2 = μ.E (fun x => h x ⬝ᵥ h x) := by simp only [rms_sq, vnorm_sq]

lemma rms_cs (μ : Law X) (h g : X → Y → ℝ) :
    |μ.E (fun x => h x ⬝ᵥ g x)| ≤ rms μ h * rms μ g := by
  rw [rms_eq, rms_eq, ← flatten_dot]
  exact dot_bound _ _

lemma rms_add (μ : Law X) (h g : X → Y → ℝ) :
    rms μ (fun x => h x + g x) ≤ rms μ h + rms μ g := by
  simp only [rms_eq, show flatten μ (fun x => h x + g x) = flatten μ h + flatten μ g from by
    ext i; simp [flatten, mul_add]]
  exact vnorm_add _ _

lemma rms_sub (μ : Law X) (h g : X → Y → ℝ) :
    rms μ (fun x => h x - g x) ≤ rms μ h + rms μ g := by
  simp only [rms_eq, show flatten μ (fun x => h x - g x) = flatten μ h - flatten μ g from by
    ext i; simp [flatten, mul_sub]]
  exact vnorm_sub _ _

lemma rms_smul (μ : Law X) (h : X → Y → ℝ) (a : ℝ) :
    rms μ (fun x => a • h x) = |a| * rms μ h := by
  simp only [rms, vnorm_scale, mul_pow, Law.E_mul_left, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq_eq_abs, abs_abs]

lemma rms_le {h : X → Y → ℝ} {a : ℝ} (ha : 0 ≤ a) (hh : Bdd μ h a) :
    rms μ h ≤ a := by
  exact Real.sqrt_le_iff.mpr ⟨ha, μ.E_le_of_forall_le fun x hx =>
    pow_le_pow_left₀ (vnorm_nn _) (hh x hx) _⟩

lemma rms_comp {h : X → Y → ℝ} {g : X → Z → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hh : ∀ x, 0 < μ x → vnorm (h x) ≤ a * vnorm (g x)) :
    rms μ h ≤ a * rms μ g := by
  rw [rms, rms, ← Real.sqrt_sq ha, ← Real.sqrt_mul (sq_nonneg _)]
  apply Real.sqrt_le_sqrt
  rw [← Law.E_mul_left]
  exact μ.E_mono fun x hx => by rw [← mul_pow]; exact pow_le_pow_left₀ (vnorm_nn _) (hh x hx) _

lemma rms_map {A : Matrix Z Y ℝ} {a : ℝ} (hA : Op A a) (μ : Law X) (h : X → Y → ℝ) :
    rms μ (fun x => A *ᵥ h x) ≤ a * rms μ h := rms_comp hA.nn fun _ _ => hA.apply _

lemma signal_norm (s : Signal μ S) {x : X} (hx : 0 < μ x) : vnorm (s.v x) = 1 := by
  rw [vnorm, s.unit x hx, Real.sqrt_one]

lemma signal_bdd (s : Signal μ S) : Bdd μ s.v 1 := fun _ hx => (signal_norm s hx).le

lemma signal_rms (s : Signal μ S) : rms μ s.v = 1 := by
  rw [rms, μ.E_congr (g := fun _ => 1) (fun x hx => by rw [signal_norm s hx, one_pow]),
    μ.E_const, Real.sqrt_one]

lemma pair_bdd {h : X → Y → ℝ} {g : X → Z → ℝ} {a b : ℝ}
    (hh : Bdd μ h a) (hg : Bdd μ g b) : Bdd μ (fun x => prodVec (h x) (g x)) (a*b) :=
  fun x hx => by
    rw [vnorm_prod]
    exact mul_le_mul (hh _ hx) (hg _ hx) (vnorm_nn _) ((vnorm_nn _).trans (hh _ hx))

end LogRank.TangentQuantum
