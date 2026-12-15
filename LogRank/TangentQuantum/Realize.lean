module
public import LogRank.TangentQuantum.Energy
public import LogRank.TangentQuantum.Transport

/-! Physical realization of the emission matrix and its reshaped norm. -/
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


def untwist (A : Matrix V (U × S) ℝ) : Matrix (U × V) S ℝ :=
  Matrix.of fun i j => A i.2 (i.1,j)

omit [DecidableEq S] [DecidableEq V] [Fintype V] in
lemma untwist_apply (A : Matrix V (U × S) ℝ) (v : S → ℝ) (a : U) (i : V) :
    (untwist A *ᵥ v) (a,i) = (A *ᵥ (push (Prod.mk a) *ᵥ v)) i := by
  rw [mulVec_mulVec]
  simp only [untwist,mulVec,dotProduct,Matrix.of_apply,mul_push_apply]

omit [DecidableEq S] [DecidableEq V] in
lemma op_by_tilt {A : Matrix (U × V) S ℝ} (h : Op (√(Fintype.card U : ℝ) • tilt A) b) :
    Op A b := by
  refine ⟨h.nn,fun v => (vnorm_iff (mul_nonneg h.nn (vnorm_nn v))).mpr ?_⟩
  rw [mul_pow,vnorm_sq,dot_sq,Fintype.sum_prod_type]
  have hp (a : U) : Fintype.card U * ∑ i, (A *ᵥ v) (a,i) ^2 ≤ b^2 * (v ⬝ᵥ v) := by
    have hm := h.quad (push (Prod.mk a) *ᵥ v)
    rw [push_mulVec_dot (fun _ _ h => (Prod.mk.inj h).2), smul_mulVec, ← vnorm_sq,
      vnorm_scale, mul_pow, sq_abs, Real.sq_sqrt (Nat.cast_nonneg _),vnorm_sq,dot_sq] at hm
    simpa only [← untwist_apply, show untwist (tilt A) = A from rfl] using hm
  cases isEmpty_or_nonempty U
  · simp only [Fintype.sum_empty]
    exact mul_nonneg (sq_nonneg _) (dot_nn _)
  have hh := sum_le_sum (s := univ) fun a _ => hp a
  rw [← Finset.mul_sum,sum_const,card_univ,nsmul_eq_mul] at hh
  exact le_of_mul_le_mul_left hh (by positivity)

omit [DecidableEq S] [DecidableEq V] in
lemma frame_action [DecidableEq U] (M : Mat S) (a : U) (v : S → ℝ) :
    ((1 : Mat U) ⊗ₖ M) *ᵥ (push (Prod.mk a) *ᵥ v) = push (Prod.mk a) *ᵥ (M *ᵥ v) := by
  rw [mulVec_mulVec,mulVec_mulVec]
  congr 1
  ext i j
  rcases i with ⟨b,i⟩
  rw [mul_push_apply]
  by_cases h : a = b <;> simp [Matrix.mul_apply,push,ite_mul,h,eq_comm]

def Bands.physical [DecidableEq U] (J : Matrix (U × S) V ℝ) : Matrix (U × V) S ℝ :=
  untwist ((axes t).U * B.flux J * ((1 : Mat U) ⊗ₖ (axes s).Uᵀ))

lemma Bands.physical_bound [DecidableEq U] (hd : 0 < d) (hm : 0 < M)
    (h : Op J b) : Op (tilt (B.physical J)) (M/d*b) :=
  ((axes_op _).on_left (B.flux_op hd hm h)).on_right
    (by simpa only [one_mul] using (Op.one U).kron (axes_op s).transpose)

lemma Bands.emit_row (h : Lift t s u J) (a : U) (x : X) (i : V) :
    B.emit u x a ⬝ᵥ axis t i =
      ∑ j, B.flux J i (a,j) * coord s j x := by
  rw [B.emit_axis]
  refine sum_congr rfl fun j _ => ?_
  rw [B.bridge_formula h, flux,mask_entry,Matrix.of_apply,wave]
  split
  · have ht := Real.mul_self_sqrt (mass_nn t i)
    have hs := Real.mul_self_sqrt (mass_nn s j)
    have hh : (√(mass s j))⁻¹ * (√(mass s j))⁻¹ = (mass s j)⁻¹ := by
      rw [← mul_inv,hs]
    calc
      _ = (√(mass s j))⁻¹ * (√(mass s j))⁻¹ *
          (√(mass t i) * √(mass t i)) * coordinates t s J i (a,j) * coord s j x := by ring
      _ = _ := by rw [ht,hh]; ring
  · ring

lemma Bands.physical_apply [DecidableEq U] (h : Lift t s u J) (a : U) (x : X) (i : V) :
    (B.physical J *ᵥ s.v x) (a,i) = B.emit u x a i := by
  rw [physical,untwist_apply, ← mulVec_mulVec,frame_action,← mulVec_mulVec]
  have he : ((B.flux J) *ᵥ (push (Prod.mk a) *ᵥ ((axes s).Uᵀ *ᵥ s.v x))) =
      (axes t).Uᵀ *ᵥ B.emit u x a := by
    ext r
    rw [mulVec_mulVec]
    change _ = axis t r ⬝ᵥ B.emit u x a
    rw [dotProduct_comm, B.emit_row h]
    rw [mulVec_apply,dotProduct]
    exact sum_congr rfl fun j _ => by
      rw [Matrix.row, mul_push_apply]
      change _ * (axis s j ⬝ᵥ s.v x) = _
      rw [dotProduct_comm,coord]
  rw [he, mulVec_mulVec,Frame.right,one_mulVec]

end LogRank.TangentQuantum
