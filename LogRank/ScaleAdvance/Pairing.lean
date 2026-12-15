module

public import LogRank.ScaleModel.JointGap
public import LogRank.ScaleAdvance.Comp

/-!
# The distinguished input in the residual pairing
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

omit [Fintype X] [Fintype Z] in
lemma variable_split (D : Scenario T C) (f : I → Role T.Labels C.H)
    (x : X) (i : I) (hi : f i = .F) :
    product (fun k => D.fields.eval (f k) x) -
      product (fun k => D.fields.eval (update f i .G k) x) =
    b.B₀ • product (fun k => D.fields.eval (update f i (.fixed (D.r x)) k) x) := by
  funext a
  simp only [product,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  have hu := ScaleAffine.update_prod f (fun t => D.fields.eval t x) a i
  rw [hu,hu,← mul_prod_erase univ _ (mem_univ i),hi]
  simp only [Fields.eval,Scenario.fields,Scenario.baseValue,Scenario.full,mulVec_add,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

/-- Local output when only the partner is stripped of its independent sample. -/
def localWord (D : Scenario T C) (g : J → Role T.Labels C.H) (j : J) (x : X) :=
  product (update (fun k => D.fields.eval (g k) x) j (D.localPart (g j) x))

omit [Fintype X] [Fintype Z] in
lemma output_split (D : Scenario T C) (g : J → Role T.Labels C.H)
    (x y : X) (j : J) :
    sampleWord (D.twin ∘ g) x (offSample j x y) =
    localWord D g j x +
    if (g j).active then b.B₀ • product (fun k =>
      D.fields.eval (update g j (.fixed ((g j).partner (D.r y) (D.w y))) k) x) else 0 := by
  have hu : sampleWord (D.twin ∘ g) x (offSample j x y) =
      product (update (fun k => D.fields.eval (g k) x) j (D.twin (g j) x y)) := by
    apply congrArg product
    funext k
    by_cases hk : k = j
    · subst k
      simp [offSample]
    simp only [offSample,Function.comp_apply,update_of_ne hk,D.twin_diag]
  rw [hu,localWord]
  have hd := ScaleAffine.update_prod (fun k => D.fields.eval (g k) x) id
  simp only [id_eq] at hd
  by_cases ha : (g j).active
  · rw [ite_eq_left ha]
    funext a
    simp only [product,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [hd,hd,ScaleAffine.update_prod g (fun t => D.fields.eval t x)]
    simp only [Scenario.twin,Scenario.remotePart,ite_eq_left ha,Fields.eval,
      Scenario.fields,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  simp [Scenario.twin,Scenario.remotePart,ha]

end LogRank.ScaleAdvance
