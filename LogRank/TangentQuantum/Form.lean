module
public import LogRank.TangentQuantum.Projection

/-! A two-sided pairing for the tangent, with separate bounds on rare labels. -/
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


def Bands.form (A : X → Matrix Y E ℝ) (f : X → E → ℝ) (g : X → Y → ℝ) : ℝ :=
  ∑ r, μ.E fun z =>
    (A z *ᵥ region s (B.right r) f z) ⬝ᵥ region t (B.left r) g z

lemma Bands.form_cs {A : X → Matrix Y E ℝ} {G : ℝ}
    (hG : 0 ≤ G) (hA : ∀ z, 0 < μ z → Op (A z) G)
    (f : X → E → ℝ) (g : X → Y → ℝ)
    (H : B.I → X → Y → ℝ)
    (hH : ∀ r z, 0 < μ z →
      (A z *ᵥ region s (B.right r) f z) ⬝ᵥ region t (B.left r) g z =
      (A z *ᵥ region s (B.right r) f z) ⬝ᵥ H r z) :
    |B.form A f g| ≤ G * rms μ f * √(∑ r, μ.E fun z => vnorm (H r z)^2) := by
  let F (r : B.I) := region s (B.right r) f
  calc
    _ ≤ ∑ r, G * (rms μ (F r) * rms μ (H r)) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
      rw [μ.E_congr (hH r), ← mul_assoc]
      exact (rms_cs μ _ _).trans (mul_le_mul_of_nonneg_right
        (rms_comp hG fun z hz => (hA z hz).apply _) (rms_nn _ _))
    _ ≤ G * (√(∑ r, rms μ (F r)^2) * √(∑ r, rms μ (H r)^2)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) hG
    _ ≤ _ := by
      rw [← mul_assoc]
      simp only [rms_sq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_iff.mpr ⟨rms_nn _ _,region_bessel s B.right B.apartR f⟩) hG)
        (Real.sqrt_nonneg _)

lemma Bands.form_bound {A : X → Matrix Y E ℝ} {G : ℝ}
    (hG : 0 ≤ G) (hA : ∀ z, 0 < μ z → Op (A z) G)
    (f : X → E → ℝ) (g : X → Y → ℝ) :
    |B.form A f g| ≤ G * rms μ f * rms μ g :=
  (B.form_cs hG hA f g (fun r => region t (B.left r) g) (fun _ _ _ => rfl)).trans
    (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_iff.mpr ⟨rms_nn _ _,region_bessel t B.left B.apartL g⟩)
      (mul_nonneg hG (rms_nn _ _)))

lemma Bands.form_rare {A : X → Matrix Y E ℝ} {G c : ℝ} {N : X → Prop}
    (hG : 0 ≤ G) (hA : ∀ z, 0 < μ z → Op (A z) G)
    (hN : ∀ z, 0 < μ z → ¬ N z → A z = 0)
    (f : X → E → ℝ) {g : X → Y → ℝ} (hg : Named μ t.v g c) :
    |B.form A f g| ≤ G * rms μ f * (c * √(μ.prob N)) := by
  let H (r : B.I) (z : X) := if N z then region t (B.left r) g z else 0
  have hc : 0 ≤ c := by obtain ⟨_,ha,_⟩ := hg; exact ha.nn
  refine (B.form_cs hG hA f g H ?_).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩) (mul_nonneg hG (rms_nn _ _)))
  · intro r z hz
    by_cases hn : N z
    · simp [H,hn]
    · simp [hN z hz hn]
  rw [mul_pow,Real.sq_sqrt (μ.prob_nn N),← E_finset]
  have he : μ.prob N = μ.E fun z => if N z then 1 else 0 := by
    simp [Law.prob,Law.E]
  rw [he, ← Law.E_mul_left]
  apply μ.E_mono
  intro z hz
  by_cases hn : N z
  · simpa only [H,hn,ite_true,mul_one] using region_point t B.left B.apartL B.active hg hz
  · simp [H,hn,vnorm]

end LogRank.TangentQuantum
