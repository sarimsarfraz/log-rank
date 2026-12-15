module
public import LogRank.TangentOptimize.Objective

/-! Directional derivatives of the quadratic map and the score. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


def HasSlope (f : ℝ → Y → ℝ) (v : Y → ℝ) :=
  ∀ i, HasDerivAt (fun t => f t i) (v i) 0

namespace HasSlope

variable {f g : ℝ → Y → ℝ} {v w : Y → ℝ}

omit [Fintype Y] in
lemma const (v : Y → ℝ) : HasSlope (fun _ => v) 0 := fun _ => hasDerivAt_const _ _

omit [Fintype Y] in
lemma line (x v : Y → ℝ) : HasSlope (fun t : ℝ => x + t • v) v := by
  intro i
  simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul, id_eq,one_mul,zero_add] using
    (hasDerivAt_const (0:ℝ) (x i)).fun_add ((hasDerivAt_id (0:ℝ)).mul_const (v i))

omit [Fintype Y] in
lemma add (hf : HasSlope f v) (hg : HasSlope g w) : HasSlope (fun t => f t + g t) (v+w) :=
  fun i => (hf i).fun_add (hg i)

omit [Fintype Y] in
lemma sub (hf : HasSlope f v) (hg : HasSlope g w) : HasSlope (fun t => f t - g t) (v-w) :=
  fun i => (hf i).fun_sub (hg i)

lemma dot (hf : HasSlope f v) (hg : HasSlope g w) :
    HasDerivAt (fun t => f t ⬝ᵥ g t) (v ⬝ᵥ g 0 + f 0 ⬝ᵥ w) 0 := by
  simp only [dotProduct,← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (A := fun i t => f t i * g t i) fun i _ => (hf i).fun_mul (hg i)

omit [Fintype Z] in
lemma map (hf : HasSlope f v) (A : Matrix Z Y ℝ) :
    HasSlope (fun t => A *ᵥ f t) (A *ᵥ v) := by
  intro i
  simpa only [zero_dotProduct,zero_add,mulVec] using (const (A i)).dot hf

omit [Fintype Y] in
lemma square (hf : HasSlope f v) :
    HasSlope (fun t => prodVec (f t) (f t)) (prodVec v (f 0) + prodVec (f 0) v) :=
  fun i => (hf i.1).fun_mul (hf i.2)

omit [Fintype Z] in
lemma poly (hf : HasSlope f v) (Q : Matrix Z (Y × Y) ℝ) (F : Matrix Z Y ℝ) :
    HasSlope (fun t => polynomial Q F (f t)) (jac Q F (f 0) *ᵥ v) := by
  rw [jac_apply,show F *ᵥ v + Q *ᵥ prodVec (f 0) v + Q *ᵥ prodVec v (f 0) =
      Q *ᵥ (prodVec v (f 0)+prodVec (f 0) v) + F *ᵥ v by rw [mulVec_add]; abel]
  exact (hf.square.map Q).add (hf.map F)

lemma normSq (hf : HasSlope f v) :
    HasDerivAt (fun t => f t ⬝ᵥ f t) (2*(f 0 ⬝ᵥ v)) 0 := by
  simpa only [dotProduct_comm v (f 0),two_mul] using hf.dot hf

lemma score_deriv (hf : HasSlope f v) (u : Y → ℝ) :
    HasDerivAt (fun t => score u (f t)) ((u-f 0) ⬝ᵥ v) 0 := by
  have h := ((const u).dot hf).fun_sub (hf.normSq.div_const 2)
  rw [zero_dotProduct,zero_add,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
  rw [sub_dotProduct]
  exact h

end HasSlope

end LogRank.TangentOptimize
