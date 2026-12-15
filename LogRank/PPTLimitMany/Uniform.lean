module
public import LogRank.PPTLimitMany.Trace
public import LogRank.PPTLayers.Main

/-! For fixed dimensions and retained counts, the trace-norm error vanishes uniformly over all extensions. -/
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

theorem uniform_open {F : Set (Mat (System A B R))} (hF : IsOpen F)
    (hh : convexHull ℝ (powers A B R) ⊆ F) :
    ∃ n : ℕ, ∀ (S : X → Type) [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)],
      (∀ j, n ≤ Fintype.card (S j)) → ∀ G : State (System A B S), Symmetric G →
      ∀ e : ∀ j, R j ↪ S j, (marginal G e).A ∈ F := by
  by_contra! h
  have he (n : ℕ) := h n
  obtain ⟨M,hM,hb⟩ := limit_any hF.isClosed_compl (fun n => by
    obtain ⟨S,_,_,hc,G,hs,e,hno⟩ := he n
    exact ⟨S,inferInstance,inferInstance,G,e,hc,hs,hno⟩)
  exact hb (hh hM)

variable [∀ j, DecidableEq (B j)] [DecidableEq A]

/-- No prescribed rate and no restriction on the finite position types. -/
theorem uniform_limit (A : Type) (B R : X → Type) [Fintype A] [DecidableEq A]
    [∀ j, Fintype (B j)] [∀ j, DecidableEq (B j)]
    [∀ j, Fintype (R j)] [∀ j, DecidableEq (R j)] {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∀ (S : X → Type) [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)],
      (∀ j, n ≤ Fintype.card (S j)) → ∀ G : State (System A B S), Symmetric G →
      ∀ e : ∀ j, R j ↪ S j, ∃ W : State (System A B R),
        W.A ∈ convexHull ℝ (powers A B R) ∧ traceNorm ((marginal G e).A - W.A) < ε := by
  let F := {M : Mat (System A B R) | ∃ W : State (System A B R),
    W.A ∈ convexHull ℝ (powers A B R) ∧ traceNorm (M - W.A) < ε}
  apply uniform_open (F := F)
  · refine isOpen_iff_mem_nhds.mpr ?_
    rintro M ⟨W,hw,he⟩
    have h := isOpen_lt (continuous_traceNorm.comp (continuous_id.sub (continuous_const
      (y := W.A)))) (continuous_const (y := ε))
    exact Filter.mem_of_superset (h.mem_nhds he) (fun _ hi => ⟨W,hw,hi⟩)
  · intro M hm
    have h := separable_density hm
    exact ⟨⟨M,h.1,h.2⟩,hm,by simpa only [sub_self,traceNorm_zero] using hε⟩

end Sites

end LogRank.PPT
