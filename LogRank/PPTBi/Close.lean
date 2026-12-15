module
public import LogRank.PPTBi.Spec
public import LogRank.PPTMirror.Loss
public import LogRank.PPTFlags.Main
public import LogRank.Heat.Basic

/-! Exact marginals and score control persist under mixtures and limits. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Bi
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker
open Mirror Real

variable {A B C D I J K X S R : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype J] [Fintype K] [Fintype X] [Fintype S] [Fintype R]

variable {M N P : Mat (A × B)} {a b : ℝ}

theorem Close.refl (M : Mat (A × B)) : Close M M 0 :=
  ⟨rfl,rfl,fun _ _ => by simp⟩

lemma Close.mono (h : Close M N a) (hab : a ≤ b) : Close M N b :=
  ⟨h.1,h.2.1,fun _ ht => (h.2.2 _ ht).trans hab⟩

lemma Close.trans (h : Close M N a) (g : Close N P b) : Close M P (a+b) := by
  refine ⟨g.1.trans h.1,g.2.1.trans h.2.1,fun T ht => ?_⟩
  exact (abs_sub_le _ (readout T N) _).trans (add_le_add (h.2.2 T ht) (g.2.2 T ht))

lemma closed (M : Mat (A × B)) (a : ℝ) :
    IsClosed {N : Mat (A × B) | Close M N a} := by
  simp only [Close,Set.ofPred_and,Set.ofPred_forall]
  refine (isClosed_eq (continuous_reduce _) continuous_const).inter
    ((isClosed_eq (continuous_reduce _) continuous_const).inter
      (isClosed_iInter fun T => isClosed_iInter fun _ => ?_))
  exact isClosed_le (continuous_const.sub (continuous_readout T)).abs continuous_const

lemma closed_flags (M : Mat (A × B)) (a : ℝ) :
    IsClosed {N : Mat (A × Flags.Site B) | Close M (Flags.removeJoint N) a} := by
  have h : Continuous (Flags.removeJoint (A := A) (B := B)) := by
    apply continuous_matrix
    intro i j
    simp only [Flags.removeJoint_apply]
    exact (continuous_id.matrix_elem _ _).add (continuous_id.matrix_elem _ _)
  exact (closed M a).preimage h

def observe (T : Mat X) : Mat X →ₗ[ℝ] ℝ where
  toFun := readout T
  map_add' := readout_add T
  map_smul' := fun a M => readout_smul T M a

def reduceLinear (e : I × J ≃ X) : Mat X →ₗ[ℝ] Mat I where
  toFun := reduce e
  map_add' := reduce_add e
  map_smul' := reduce_smul e

lemma Close.mix (μ : Law X) (F : X → Mat (A × B)) (ν : X → ℝ)
    (h : ∀ x, Close M (F x) (ν x)) :
    Close M (∑ x, μ x • F x) (μ.E ν) := by
  have hm {I J : Type} [Fintype J] (e : I × J ≃ A × B)
      (h : ∀ x, reduce e (F x) = reduce e M) :
      reduce e (∑ x, μ x • F x) = reduce e M := by
    change reduceLinear e _ = _
    simp only [map_sum,map_smul,show ∀ x, reduceLinear e (F x) = reduce e M from h,
      ← Finset.sum_smul,μ.total,one_smul]
  refine ⟨hm _ (fun x => (h x).1),hm _ (fun x => (h x).2.1),fun T ht => ?_⟩
  have he : readout T (∑ x, μ x • F x) = μ.E (fun x => readout T (F x)) := by
    change observe T _ = _
    simp only [map_sum,map_smul,smul_eq_mul]
    rfl
  rw [he,← μ.E_const (readout T M),← Law.E_sub]
  exact (μ.abs_E_le _).trans (μ.E_mono fun x _ => (h x).2.2 _ ht)

end LogRank.PPT.Bi
