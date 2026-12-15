module
public import LogRank.PPTLimitMany.Repair

/-! Uniform trace-norm approximation preserving the spectator and all individual sites. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open scoped MatrixOrder

namespace Sites

variable {A X : Type} {B R S : X → Type}
    [Fintype A] [Fintype X] [DecidableEq X] [∀ j, Fintype (B j)]
    [∀ j, Fintype (R j)] [∀ j, DecidableEq (R j)]

def Preserves (f : Mat (System A B R) → Mat (System A B R)) : Prop :=
  Continuous f ∧ ∀ H : State (System A B R), Symmetric H →
    ∃ W : State (System A B R), W.A = f H.A ∧ W.A ∈ convexHull ℝ (powers A B R) ∧
      W.leftMarg = H.leftMarg ∧
      ∀ j s, (one W j s).rightMarg = (one H j s).rightMarg

/-- At each product mixture there is a continuous map fixing this mixture and
sending every symmetric state to a mixture with its original single-site marginals. -/
theorem continuous_correction {M : Mat (System A B R)}
    (hm : M ∈ convexHull ℝ (powers A B R)) : ∃ f, Preserves f ∧ f M = M := by
  obtain ⟨Y,_,μ,α,β,hp,rfl⟩ := Correction.representation hm
  exact ⟨Correction.repair μ α β,⟨Correction.continuous_repair μ α β,
    fun _ hs => Correction.repair_exact μ α β hs⟩,Correction.repair_self μ α β hp⟩

/-- Uniform convergence in trace norm, with the marginal constraints imposed exactly. -/
theorem uniform_exact (A : Type) (B R : X → Type) [Fintype A] [DecidableEq A]
    [∀ j, Fintype (B j)] [∀ j, DecidableEq (B j)]
    [∀ j, Fintype (R j)] [∀ j, DecidableEq (R j)] {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∀ (S : X → Type) [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)],
      (∀ j, n ≤ Fintype.card (S j)) → ∀ G : State (System A B S), Symmetric G →
      ∀ e : ∀ j, R j ↪ S j, ∃ W : State (System A B R),
        W.A ∈ convexHull ℝ (powers A B R) ∧ traceNorm ((marginal G e).A - W.A) < ε ∧
        W.leftMarg = G.leftMarg ∧
        ∀ j s t, (one W j s).rightMarg = (one G j t).rightMarg := by
  let F := {M : Mat (System A B R) | ∃ f, Preserves f ∧ traceNorm (M - f M) < ε}
  have hf : IsOpen F := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro M ⟨f,hh,he⟩
    have h := isOpen_lt (continuous_traceNorm.comp (continuous_id.sub hh.1))
      (continuous_const (y := ε))
    exact Filter.mem_of_superset (h.mem_nhds he) (fun _ hi => ⟨f,hh,hi⟩)
  have hh : convexHull ℝ (powers A B R) ⊆ F := by
    intro M hm
    obtain ⟨f,hf,he⟩ := continuous_correction hm
    exact ⟨f,hf,by rwa [he,sub_self,traceNorm_zero]⟩
  obtain ⟨n,hn⟩ := uniform_open hf hh
  refine ⟨n,fun S _ _ hS G hs e => ?_⟩
  obtain ⟨f,hf,he⟩ := hn S hS G hs e
  obtain ⟨W,hw,hW,ha,hb⟩ := hf.2 _ (hs.marginal e)
  refine ⟨W,hW,by rw [hw]; exact he,ha.trans (marginal_left G e),fun j s t => ?_⟩
  rw [hb,one_marginal,hs.one j _ t]

end Sites

end LogRank.PPT
