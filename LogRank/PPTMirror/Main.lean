module
public import LogRank.PPTMirror.Smooth
public import LogRank.PPTMirror.Positive

/-! Simultaneous quantum reflection, including states with a nontrivial kernel. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Mirror
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker
open Reflection

open Filter Topology Limit

lemma firstCountable (X : Type) [Fintype X] : FirstCountableTopology (Mat X) := by
  change FirstCountableTopology (X → X → ℂ)
  infer_instance

theorem reflection : ReflectionTheorem := by
  intro X _ _ G
  let := firstCountable (X × X)
  obtain ⟨U,hU⟩ := full G
  choose S hS using fun n => positive (smooth_pos n hU G)
  obtain ⟨M,hM,f,hf,hm⟩ :=
    (densities_compact (X × X)).tendsto_subseq fun n => (S n).mem
  let R : State (X × X) := ⟨M,hM.1,hM.2⟩
  have hg := (smooth_limit U G).comp hf.tendsto_atTop
  refine ⟨R,?_,?_,?_⟩
  · refine tendsto_nhds_unique
      (((continuous_reduce (Equiv.refl (X × X))).tendsto M).comp hm) ?_
    exact hg.congr' (Eventually.of_forall fun n => (hS (f n)).1.symm)
  · refine tendsto_nhds_unique
      (((continuous_reduce (Equiv.prodComm X X)).tendsto M).comp hm) ?_
    have ht : Continuous (fun A : Mat X => Aᵀ) := continuous_id.matrix_transpose
    exact ((ht.tendsto G.A).comp hg).congr'
      (Eventually.of_forall fun n => (hS (f n)).2.1.symm)
  intro I J K _ _ _ _ _ _ e T ht
  have ho := ((continuous_readout T).tendsto _).comp (((continuous_reduce e).tendsto _).comp hg)
  have hc := ((continuous_readout (pt T)).tendsto _).comp
    (((continuous_reduce (crossed e)).tendsto _).comp hm)
  have he := (conditional_limit U G e).comp hf.tendsto_atTop
  rw [original_eq,State.retain_A,cross_eq]
  apply le_of_tendsto_of_tendsto (ho.sub hc).abs ((he.const_mul 2).sqrt)
  refine Eventually.of_forall fun n => ?_
  have h := (hS (f n)).2.2 e T ht
  rw [original_eq,State.retain_A,cross_eq] at h
  exact h

end LogRank.PPT.Mirror
