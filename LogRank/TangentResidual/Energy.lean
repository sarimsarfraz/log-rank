module

public import LogRank.TangentResidual.Spec
public import LogRank.TangentAlgebra.Tensor
public import LogRank.TangentAlgebra.Stack

/-!
# Nuclear energy carried by the slices of a weighted stack
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentResidual
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function TangentAlgebra

open ScaleModel
variable {X U V W : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype W]

lemma stacked_dot (ν : Law X) (f : X → Matrix U V ℝ) (v : V → ℝ) :
    (weightedStack ν f *ᵥ v) ⬝ᵥ (weightedStack ν f *ᵥ v) =
      ν.E (fun x => (f x *ᵥ v) ⬝ᵥ (f x *ᵥ v)) := by
  have he (x : X) (i : U) :
      (weightedStack ν f *ᵥ v) (x,i) = √(ν x) * (f x *ᵥ v) i := by
    simp only [mulVec_apply,dotProduct,Matrix.row_apply,weightedStack_apply,mul_sum,mul_assoc]
  simp only [dot_sq,Fintype.sum_prod_type,he,mul_pow,sq_sqrt (ν.nn _),Law.E,← mul_sum]

lemma stacked_ip (ν : Law X) (f g : X → Matrix U V ℝ) :
    ip (weightedStack ν f) (weightedStack ν g) = ν.E (fun x => ip (f x) (g x)) := by
  rw [ip,weightedStack_gram,matMean,trace_sum]
  simp only [trace_smul,smul_eq_mul,ip,Law.E]

/-- Rescale a polar test in each slice by that slice's trace norm, then
test once against the entire stack. This avoids a decomposition into
singular vectors and works with zero slices and null labels. -/
theorem stacked_nuclear (ν : Law X) (f : X → Matrix U V ℝ) :
    ν.E (fun x => nuclear (f x)^2) ≤ nuclear (weightedStack ν f)^2 := by
  choose O ho he using fun x => ScaleNuclear.polar (f x)
  let a := ν.E (fun x => nuclear (f x)^2)
  have ha : 0 ≤ a := ν.E_nonneg (fun _ => sq_nonneg _)
  rcases ha.eq_or_lt with h|h
  · exact h.symm.le.trans (sq_nonneg _)
  let B := fun x => nuclear (f x) • O x
  have hb : Op (weightedStack ν B) (√a) := by
    refine ⟨sqrt_nonneg _,fun v => ?_⟩
    rw [vnorm_iff (mul_nonneg (sqrt_nonneg _) (vnorm_nn _)),mul_pow,sq_sqrt ha,vnorm_sq,
      stacked_dot]
    calc
      _ ≤ ν.E (fun x => nuclear (f x)^2 * (v ⬝ᵥ v)) := by
        apply ν.E_mono
        intro x _
        rw [show B x = _ from rfl,smul_mulVec,smul_dotProduct,dotProduct_smul,smul_eq_mul,
          smul_eq_mul,← mul_assoc,← sq]
        exact mul_le_mul_of_nonneg_left (ho x v) (sq_nonneg _)
      _ = _ := by simp only [a,Law.E,sum_mul,mul_assoc]
  have h' := op_dual hb (sqrt_pos.mpr h) (weightedStack ν f)
  rw [stacked_ip] at h'
  have ht : ν.E (fun x => ip (B x) (f x)) = a := by
    apply ν.E_congr
    intro x _
    exact (ip_scale _ _ _).trans (by rw [ip_comm,he,sq])
  rw [ht] at h'
  have hn := pow_le_pow_left₀ ha h' 2
  rw [mul_pow,sq_sqrt ha,sq a] at hn
  exact le_of_mul_le_mul_left hn h

variable {n : ℕ}

lemma productBound_pos (n : ℕ) : 0 < productBound n := by unfold productBound; positivity

lemma multiplication_op (W : Type) [Fintype W] (n : ℕ) :
    Op (ScaleAlgebra.mul W n n) (productBound n) := by
  refine ⟨(productBound_pos n).le,fun v => ?_⟩
  rw [vnorm_iff (mul_nonneg (productBound_pos n).le (vnorm_nn _)),mul_pow,vnorm_sq]
  simpa [productBound] using mul_bound (W := W) (le_refl n) (le_refl n) v

lemma square_fnorm (A : Matrix (Graded W n) V ℝ) :
    fnorm (square A) ≤ productBound n * fnorm A ^ 2 := by
  simpa only [square,fnorm_kron,sq] using op_fnorm_left (multiplication_op W n) (A ⊗ₖ A)

lemma square_nuclear (A : Matrix (Graded W n) V ℝ) :
    nuclear (square A) ≤ productBound n * nuclear A ^ 2 := by
  rw [square,sq]
  exact (op_nuclear_left (multiplication_op W n) (productBound_pos n) _).trans
    (mul_le_mul_of_nonneg_left (nuclear_kron _ _) (productBound_pos n).le)

omit [Fintype U] in
lemma square_mul (A : Matrix (Graded W n) V ℝ) (B : Matrix V U ℝ) :
    square (A * B) = square A * (B ⊗ₖ B) := by
  rw [square,square,mul_kronecker_mul,Matrix.mul_assoc]

omit [Fintype V] [Fintype W] in
lemma matMean_symm {ν : Law X} {f : X → Matrix (Graded W n) V ℝ}
    (h : ∀ x, 0 < ν x → Symmetric (f x)) : Symmetric (matMean ν f) := by
  intro d w σ i
  rw [matMean_apply,matMean_apply]
  exact ν.E_congr fun x hx => h x hx d w σ i

omit [Fintype U] [Fintype V] in
lemma mean_center_kron (ν : Law X) (f : X → Matrix U V ℝ) :
    matMean ν (fun x => center ν f x ⊗ₖ center ν f x) =
      matMean ν (fun x => f x ⊗ₖ f x) - matMean ν f ⊗ₖ matMean ν f := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [matMean_apply,center,kron_entry,Matrix.sub_apply]
  have hr (g : X → ℝ) (c : ℝ) : ν.E (fun x => g x * c) = ν.E g * c := by
    simp only [Law.E,Finset.sum_mul,mul_assoc]
  simp only [sub_mul,mul_sub,ν.E_sub,ν.E_const,ν.E_mul_left,hr,sub_self,sub_zero]

omit [Fintype V] in
lemma mean_center_square (ν : Law X) (f : X → Matrix (Graded W n) V ℝ) :
    matMean ν (fun x => square (center ν f x)) =
      matMean ν (fun x => square (f x)) - square (matMean ν f) := by
  simp only [square,mul_matMean,mean_center_kron,Matrix.mul_sub]

end LogRank.TangentResidual

