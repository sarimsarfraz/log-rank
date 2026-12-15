module
public import LogRank.TangentArity.Regular
public import LogRank.ScaleSigns.Variance

/-!
# Variance after changing the law

All block tests are centered at their original expectations. The finite
sign estimate applies to the average under the changed law as well.
-/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleSigns
variable {X V S : Type} [Fintype X] [Fintype V] [Fintype S]
  {μ ν : Law X} {a : Signal μ V} {k c r : ℝ} {A : Mat V} {F : S → Mat V} {p : ℕ}

lemma changed_square (hk : 2 ≤ k) (hl : 384 ≤ log k) (hs : Scalar μ k 1 a.v)
    (hg : Change μ ν (k^(1/2:ℝ))) (h : Op A r) :
    ν.E (fun x => (test A a.v a.v x - μ.E (test A a.v a.v))^2) ≤ 4*k^(-(1/6:ℝ)) * r^2 := by
  have hu := unit a
  have hm : Mixed μ k 1 a.v a.v := hs
  have ht := mixed_abs hk (by norm_num : (0:ℝ) < 1/2) (by norm_num)
    (by norm_num; exact hl) hu hu hm
    (show Change μ ν (k^(1-(1/2:ℝ))) by norm_num; exact hg) h
  have hh := (μ.abs_E_le _).trans (μ.E_le_of_forall_le (test_bound h hu hu))
  have hr := h.nn
  calc
    _ ≤ ν.E (fun x => 2*r*|test A a.v a.v x - μ.E (test A a.v a.v)|) := by
      refine ν.E_mono fun x hx => ?_
      rw [← sq_abs,sq]
      exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans
        (by linarith only [hh,test_bound h hu hu x (hg.ac x hx)])) (abs_nonneg _)
    _ ≤ _ := by
      rw [Law.E_mul_left]
      rw [show -(1/2)/3 = -(1/6:ℝ) by ring] at ht
      exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2*r)).trans_eq (by ring)

lemma changed_energy (μ ν : Law X) (F : S → Mat V) (u : X → V → ℝ) :
    let f := fun x => ScaleSigns.block F (u x) (u x)
    ν.E (fun x => vnorm (f x - mean μ f)^2) =
      (signs S).E (fun b =>
        ν.E (fun x => (test (series F b) u u x - μ.E (test (series F b) u u))^2)) := by
  dsimp only
  simp only [sign_energy,sub_dotProduct,mean_dot,block_dot]
  rw [Law.E_comm]
  rfl

theorem changed_variance (hk : 2 ≤ k) (hl : 384 ≤ log k) (hs : Scalar μ k 1 a.v)
    (hg : Change μ ν (k^(1/2:ℝ))) (hc : 0 < c)
    (hf : SquareSum F c) (ht : SquareSum (fun s => (F s)ᵀ) c)
    (hp : 1 ≤ p) (hi : (Fintype.card V : ℝ) + Fintype.card V ≤ 4^p) :
    let f := fun x => ScaleSigns.block F (a.v x) (a.v x)
    ν.E (fun x => vnorm (f x - mean μ f)^2) ≤ 128*p*c*k^(-(1/6:ℝ)) := by
  obtain ⟨B,hb,he⟩ := khintchine hc hf ht hp hi
  dsimp only
  rw [changed_energy]
  calc
    _ ≤ (signs S).E (fun b => 4*k^(-(1/6:ℝ)) * B b) := by
      refine Law.E_mono _ fun b _ => ?_
      simpa only [Real.sq_sqrt (hb b).1] using changed_square hk hl hs hg (hb b).2
    _ ≤ _ := by
      have : 0 < k := by linarith
      rw [Law.E_mul_left]
      exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 4*k^(-(1/6:ℝ)))).trans_eq (by ring)

end LogRank.TangentArity.Cut
