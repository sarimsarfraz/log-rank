module
public import LogRank.TangentArity.Grouping
public import LogRank.ScaleModel.PencilSlots

/-!
# Projection onto the symmetric tensors of all repeated slots
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel CubePower
open ScaleTransfer.Coord Entropy.Law
open scoped Classical Matrix Kronecker ComplexOrder

namespace Total
variable {I A H : Type} [Fintype I] [Fintype A] [DecidableEq A] [Fintype H]

def act (e : (A → I) ≃ H) (σ : Equiv.Perm A) : Equiv.Perm H :=
  (e.symm.trans (Equiv.arrowCongr σ.symm (Equiv.refl I))).trans e

def average (e : (A → I) ≃ H) : Mat H :=
  ∑ σ : Equiv.Perm A, uniform (Equiv.Perm A) σ • push (act e σ).symm

omit [Fintype I] in
lemma op_average (e : (A → I) ≃ H) (f : H → ℂ) (z : A → I) :
    opC (average e) f (e z) = Transport.sym (f ∘ e) z := by
  have he (σ : Equiv.Perm A) : act e σ (e z) = e (z ∘ σ) := by
    simp only [act,Equiv.trans_apply,Equiv.symm_apply_apply]
    rfl
  have hm (σ : Equiv.Perm A) : opC (push (act e σ).symm) f (e z) = f (e (z ∘ σ)) := by
    rw [opC_push,Equiv.symm_symm,he]
  simp only [average,opC,mulVec_apply,dotProduct,Matrix.row_apply,Matrix.map_apply,
    Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Complex.ofReal_sum,Complex.ofReal_mul,
    sum_mul,mul_assoc,Transport.sym,meanC,Function.comp_apply]
  rw [sum_comm]
  exact sum_congr rfl fun σ _ => by rw [← Finset.mul_sum]; exact congrArg (_ * ·) (hm σ)

omit [Fintype I] in
lemma fixed (e : (A → I) ≃ H) (v : I → ℝ) (f : H → ℝ)
    (hf : ∀ z, f (e z) = ∏ i, v (z i)) :
    (average e)ᵀ *ᵥ f = f := by
  funext h
  obtain ⟨z,rfl⟩ := e.surjective h
  have ht (σ : Equiv.Perm A) : f ((act e σ).symm (e z)) = f (e z) := by
    have he : (act e σ).symm (e z) = e (z ∘ σ.symm) := by
      simp only [act,Equiv.symm_trans_apply,Equiv.symm_apply_apply]
      rfl
    rw [he,hf,hf]
    exact σ.symm.prod_comp (fun i => v (z i))
  simp only [average,transpose_sum,transpose_smul,sum_mulVec,smul_mulVec,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,push_tr_apply,ht,← Finset.sum_mul,
    Law.total,one_mul]

def curry (I : Type) (m n : ℕ) :
    (Fin n × Option (Fin m) → I) ≃ (Fin n → I × (Fin m → I)) :=
  (Equiv.curry (Fin n) (Option (Fin m)) I).trans
    (Equiv.arrowCongr (Equiv.refl (Fin n)) (pack I (Fin m)).symm)

omit [Fintype I] in
lemma repeated_eq (m n : ℕ) (w : I × (Fin m → I) → ℂ) :
    pw n w ∘ curry I m n =
      Transport.repeated (fun a => w ((pack I (Fin m)).symm a)) n := rfl

end Total

theorem projection {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]
    {μ : Law X} (u : Signal μ I) (m n : ℕ) :
    ∃ D : Mat (Fin n → I × (Fin m → I)),
      (∀ x, 0 < μ x → Dᵀ *ᵥ ((u.prod (u.copies m)).copies n).v x =
        ((u.prod (u.copies m)).copies n).v x) ∧
      ∀ w : I × (Fin m → I) → ℂ, cnorm (opC D (pw n w)) ≤ cnorm w ^ n ∧
        cnorm (opC D (pw n w)) =
          cnorm (Transport.sym (Transport.repeated (fun a => w ((pack I (Fin m)).symm a)) n)) := by
  let e := Total.curry I m n
  refine ⟨Total.average e,?_,?_⟩
  · intro x _
    refine Total.fixed e (u.v x) _ (fun z => ?_)
    rw [Fintype.prod_prod_type]
    simp_rw [Fintype.prod_option]
    rfl
  intro w
  have ht : cnorm (opC (Total.average e) (pw n w)) =
      cnorm (Transport.sym (pw n w ∘ e)) := by
    rw [cnorm,cnorm]
    exact congrArg sqrt (Fintype.sum_equiv e _ _
      (fun z => by rw [Total.op_average])).symm
  refine ⟨?_,ht.trans (by rw [show e = Total.curry I m n by rfl,Total.repeated_eq])⟩
  rw [ht,← cnorm_pw]
  refine (le_of_sq_le_sq (Transport.cnorm_sym _) (cnorm_nn _)).trans_eq ?_
  rw [cnorm,cnorm]
  exact congrArg sqrt (Fintype.sum_equiv e _ _ (fun _ => rfl))

end LogRank.TangentArity.Cut

