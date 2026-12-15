module

public import LogRank.TangentAlgebra.Spec

/-!
# Weighted matrix stacks, means and centered energy
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentAlgebra
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

variable {X U V W : Type} [Fintype X]

lemma matMean_apply (ν : Law X) (f : X → Matrix U V ℝ) (i j) :
    matMean ν f i j = ν.E (fun x => f x i j) := by
  simp only [matMean,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Law.E]

lemma matMean_congr {ν : Law X} {f g : X → Matrix U V ℝ}
    (h : ∀ x, 0 < ν x → f x = g x) : matMean ν f = matMean ν g := by
  ext i j
  rw [matMean_apply,matMean_apply]
  exact ν.E_congr fun x hx => by rw [h _ hx]

lemma matMean_add (ν : Law X) (f g : X → Matrix U V ℝ) :
    matMean ν (fun x => f x + g x) = matMean ν f + matMean ν g := by
  simp only [matMean,smul_add,sum_add_distrib]

lemma matMean_sub (ν : Law X) (f g : X → Matrix U V ℝ) :
    matMean ν (fun x => f x - g x) = matMean ν f - matMean ν g := by
  simp only [matMean,smul_sub,sum_sub_distrib]

@[simp] lemma matMean_const (ν : Law X) (A : Matrix U V ℝ) :
    matMean ν (fun _ => A) = A := by rw [matMean,← sum_smul,ν.total,one_smul]

@[simp] lemma matMean_center (ν : Law X) (f : X → Matrix U V ℝ) :
    matMean ν (center ν f) = 0 := by
  unfold center
  rw [matMean_sub,matMean_const,sub_self]

lemma matMean_transpose (ν : Law X) (f : X → Matrix U V ℝ) :
    matMean ν (fun x => (f x)ᵀ) = (matMean ν f)ᵀ := by
  ext i j
  rw [matMean_apply,transpose_apply,matMean_apply]
  rfl

lemma matMean_mul [Fintype V] (ν : Law X) (f : X → Matrix U V ℝ) (A : Matrix V W ℝ) :
    matMean ν (fun x => f x * A) = matMean ν f * A := by
  simp only [matMean,Matrix.sum_mul,Matrix.smul_mul]

lemma mul_matMean [Fintype V] (ν : Law X) (A : Matrix U V ℝ) (f : X → Matrix V W ℝ) :
    matMean ν (fun x => A * f x) = A * matMean ν f := by
  simp only [matMean,Matrix.mul_sum,Matrix.mul_smul]

lemma center_mul [Fintype V] (ν : Law X) (f : X → Matrix U V ℝ) (A : Matrix V W ℝ) :
    center ν (fun x => f x * A) = fun x => center ν f x * A := by
  funext x
  simp only [center,matMean_mul,Matrix.sub_mul]

lemma weightedStack_apply (ν : Law X) (f : X → Matrix U V ℝ) (x i j) :
    weightedStack ν f (x,i) j = √(ν x) * f x i j := rfl

lemma weightedStack_congr {ν : Law X} {f g : X → Matrix U V ℝ}
    (h : ∀ x, 0 < ν x → f x = g x) : weightedStack ν f = weightedStack ν g := by
  ext ⟨x,i⟩ j
  rcases (ν.nn x).eq_or_lt with hn|hn
  · simp [weightedStack,← hn]
  rw [weightedStack_apply,weightedStack_apply,h x hn]

lemma weightedStack_add (ν : Law X) (f g : X → Matrix U V ℝ) :
    weightedStack ν (fun x => f x + g x) = weightedStack ν f + weightedStack ν g := by
  ext ⟨x,i⟩ j
  simp only [weightedStack_apply,Matrix.add_apply,mul_add]

lemma weightedStack_sub (ν : Law X) (f g : X → Matrix U V ℝ) :
    weightedStack ν (fun x => f x - g x) = weightedStack ν f - weightedStack ν g := by
  ext ⟨x,i⟩ j
  simp only [weightedStack_apply,Matrix.sub_apply,mul_sub]

lemma weightedStack_mul [Fintype V] (ν : Law X) (f : X → Matrix U V ℝ) (A : Matrix V W ℝ) :
    weightedStack ν (fun x => f x * A) = weightedStack ν f * A := by
  ext ⟨x,i⟩ j
  simp only [weightedStack_apply,Matrix.mul_apply,mul_sum,mul_assoc]

lemma weightedStack_gram [Fintype U] (ν : Law X) (f : X → Matrix U V ℝ)
    (g : X → Matrix U W ℝ) :
    (weightedStack ν f)ᵀ * weightedStack ν g = matMean ν (fun x => (f x)ᵀ * g x) := by
  ext i j
  simp only [matMean_apply,Law.E,Matrix.mul_apply,Fintype.sum_prod_type,transpose_apply,
    weightedStack_apply,mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun k _ => ?_
  rw [mul_mul_mul_comm,mul_self_sqrt (ν.nn _)]

lemma weightedStack_center [Fintype U] (ν : Law X) (f : X → Matrix U V ℝ) :
    (weightedStack ν (center ν f))ᵀ * weightedStack ν (center ν f) =
      (weightedStack ν f)ᵀ * weightedStack ν f - (matMean ν f)ᵀ * matMean ν f := by
  rw [weightedStack_gram,weightedStack_gram]
  simp only [center,transpose_sub,Matrix.sub_mul,Matrix.mul_sub,matMean_sub,matMean_mul,
    mul_matMean,matMean_const,matMean_transpose,sub_self,sub_zero]

variable [Fintype U] [Fintype V]

lemma weightedStack_fnorm (ν : Law X) (f : X → Matrix U V ℝ) :
    fnorm (weightedStack ν f)^2 = ν.E (fun x => fnorm (f x)^2) := by
  simp only [fnorm_sq,hs2,Law.E,Fintype.sum_prod_type,weightedStack_apply,mul_pow,
    sq_sqrt (ν.nn _),← mul_sum]

lemma center_energy (ν : Law X) (f : X → Matrix U V ℝ) :
    fnorm (weightedStack ν (center ν f))^2 =
      fnorm (weightedStack ν f)^2 - fnorm (matMean ν f)^2 := by
  rw [fnorm_sq,fnorm_sq,fnorm_sq,hs2_tr,weightedStack_center,trace_sub,hs2_tr,hs2_tr]

lemma center_fnorm (ν : Law X) (f : X → Matrix U V ℝ) :
    fnorm (weightedStack ν (center ν f)) ≤ fnorm (weightedStack ν f) := by
  nlinarith only [fnorm_nn (weightedStack ν f),center_energy ν f,sq_nonneg (fnorm (matMean ν f))]

lemma matMean_fnorm (ν : Law X) (f : X → Matrix U V ℝ) :
    fnorm (matMean ν f) ≤ fnorm (weightedStack ν f) := by
  nlinarith only [fnorm_nn (weightedStack ν f),center_energy ν f,
    sq_nonneg (fnorm (weightedStack ν (center ν f)))]

lemma matMean_nuclear (ν : Law X) (f : X → Matrix U V ℝ) :
    nuclear (matMean ν f) ≤ ν.E (fun x => nuclear (f x)) := by
  obtain ⟨B,hB,hb⟩ := ScaleNuclear.polar (matMean ν f)
  rw [← hb,ip_flip,← matMean_mul,matMean,trace_sum]
  refine sum_le_sum fun x _ => ?_
  rw [trace_smul,smul_eq_mul,← ip_flip]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (dual _ hB)) (ν.nn _)

lemma weightedStack_const_nuclear (ν : Law X) (A : Matrix U V ℝ) :
    nuclear (weightedStack ν (fun _ => A)) = nuclear A := by
  have h := ScaleNuclear.product_eq
    (show (weightedStack ν (fun _ => A))ᵀ * weightedStack ν (fun _ => A) = Aᵀ * A by
      rw [weightedStack_gram,matMean_const]) (1 : Mat V)
  simpa only [transpose_one,Matrix.mul_one] using h

lemma weightedStack_lower (ν : Law X) (f : X → Matrix U V ℝ) :
    nuclear (weightedStack ν f) ≤ nuclear (weightedStack ν (center ν f)) +
      nuclear (matMean ν f) := by
  rw [← weightedStack_const_nuclear ν (matMean ν f)]
  apply le_trans _ (ScaleNuclear.triangle _ _)
  unfold center
  rw [weightedStack_sub,sub_add_cancel]

end LogRank.TangentAlgebra

