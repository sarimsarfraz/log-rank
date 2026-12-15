module

public import LogRank.ScaleAdvance.Pairing

/-!
# Recovery of the residual recurrence from split-sample words
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAdvance
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleTransfer ScaleModel ScaleAlgebra
open Finset Matrix ScaleAffine
open scoped Classical Matrix Kronecker

open Function
variable {X Z I J : Type} [Fintype X] [Fintype Z]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {μ : Law X} {b : ReplaceData} {T : Tape X Z b.p} {C : Chart X Z b.p}
  {D : Scenario T C} {G R τ δ κ ε : ℝ}
  {A : Matrix (J → Z) (I → Z) ℝ}
  {f : I → Role T.Labels C.H} {g : J → Role T.Labels C.H}

  {K : X → Matrix (J → Z) C.H ℝ} {i : I}

def interaction (μ : Law X) (D : Scenario T C) (A : Matrix (J → Z) (I → Z) ℝ)
    (f : I → Role T.Labels C.H) (g : J → Role T.Labels C.H) (i : I) (j : J) : ℝ :=
  μ.E fun y => observed μ D.fields A (update f i (.fixed (D.r y)))
    (update g j (.fixed ((g j).partner (D.r y) (D.w y))))

def localTerm (μ : Law X) (D : Scenario T C) (K : X → Matrix (J → Z) C.H ℝ)
    (g : J → Role T.Labels C.H) (j : J) : ℝ :=
  μ.E fun y => μ.E fun x => localWord D g j x ⬝ᵥ K x *ᵥ D.r y

lemma output_test
    (hk : ∀ x, 0 < μ x → ∀ y, K x *ᵥ y = A *ᵥ product (fun k =>
      D.fields.eval (update f i (.fixed y) k) x)) (j : J) :
    (μ.E fun y => μ.E fun x =>
      sampleWord (D.twin ∘ g) x (offSample j x y) ⬝ᵥ K x *ᵥ D.r y) =
    localTerm μ D K g j + b.B₀ * (if (g j).active then interaction μ D A f g i j else 0) := by
  by_cases ha : (g j).active
  · rw [ite_eq_left ha,interaction,localTerm,← Law.E_mul_left,← Law.E_add]
    refine μ.E_congr fun y _ => ?_
    rw [observed,← Law.E_mul_left,← Law.E_add]
    refine μ.E_congr fun x hx => ?_
    rw [output_split,ite_eq_left ha,add_dotProduct,smul_dotProduct,hk x hx]
    rfl
  simp only [output_split,ite_eq_right ha,add_zero,mul_zero,localTerm]

lemma input_test
    (hk : ∀ x, 0 < μ x → ∀ y, K x *ᵥ y = A *ᵥ product (fun k =>
      D.fields.eval (update f i (.fixed y) k) x)) (hi : f i = .F) :
    observed μ D.fields A f g - observed μ D.fields A (update f i .G) g =
      b.B₀ * (μ.E fun x => sampleWord (D.twin ∘ g) x (fun _ => x) ⬝ᵥ K x *ᵥ D.r x) := by
  rw [observed,observed,← Law.E_sub,← Law.E_mul_left]
  refine μ.E_congr fun x hx => ?_
  rw [← dotProduct_sub,← Matrix.mulVec_sub,variable_split D f x i hi,Matrix.mulVec_smul,
    dotProduct_smul,hk x hx]
  simp only [sampleWord,Function.comp_apply,D.twin_diag,smul_eq_mul]

lemma recurrence
    (hk : ∀ x, 0 < μ x → ∀ y, K x *ᵥ y = A *ᵥ product (fun k =>
      D.fields.eval (update f i (.fixed y) k) x)) (hi : f i = .F) :
    observed μ D.fields A f g -
      (observed μ D.fields A (update f i .G) g +
        b.B₀^2 * ∑ j with (g j).active, interaction μ D A f g i j) =
    b.B₀ * (jointGap μ K D.r (D.twin ∘ g) + ∑ j, localTerm μ D K g j) := by
  rw [← sub_sub,input_test hk hi,jointGap]
  simp only [output_test hk,sum_add_distrib,← mul_sum,← sum_filter]
  ring

end LogRank.ScaleAdvance
