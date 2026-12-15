module
public import LogRank.ScaleModel.JointRegular
public import LogRank.ScaleModel.GapError

/-! Converting a primitive discrepancy to the channel expression on the support of the law. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker


open ScaleAffine ScaleTransfer ScaleCuts
variable {X Z U I J : Type} [Fintype X] [Fintype Z] [Fintype U]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {μ ν : Law X} {b : ReplaceData} {T : Tape X Z b.p} {C : Chart X Z b.p}
  {D : Scenario T C} {G R τ δ κ ε : ℝ}

open Channel
namespace Scenario

variable {z : X → C.H → ℝ} {a : X → U → ℝ}
  {L : Matrix (J → Z) (U × C.H) ℝ} {f : J → TwinField X Z}
  {A : J → Channel Z b.p} {u : ∀ j, X → (A j).U → ℝ}
  {g : ∀ j, X → (A j).J → ℝ} {w : ∀ j, X → (A j).H → ℝ}

variable (ho : ∀ j, D.Realizes μ G (f j) (A j) (u j) (g j) (w j))

include ho

omit [DecidableEq J] in
lemma sample_eq {x : X} (hx : 0 < μ x) {v : J → X} (hv : ∀ j, 0 < μ (v j)) :
    sampleWord f x v = realValue A (fun x j => u j x) (fun x j => g j x) x
      (fun j => w j (v j)) := by
  exact congrArg product (funext fun j => ((ho j).eq x hx _ (hv j)).symm)

lemma sample_swapped {x y : X} (hx : 0 < μ x) (hy : 0 < μ y) (j : J) :
    sampleWord f x (offSample j x y) = realValue A (fun x j => u j x) (fun x j => g j x)
      x (Function.update (fun k => w k x) j (w j y)) := by
  rw [sample_eq ho hx (fun k => offSample_support j k hx hy)]
  apply congrArg (realValue A _ _ x)
  funext k
  by_cases hk : k=j
  · subst k
    rw [offSample,Function.update_self,Function.update_self]
  · rw [offSample,Function.update_of_ne hk,Function.update_of_ne hk]

lemma gap_channel :
    jointGap μ (fun x => slice L (a x)) z f =
      difference μ L z a A (fun x j => u j x) (fun x j => g j x) (fun x j => w j x) := by
  unfold jointGap difference
  refine congrArg₂ (· - ·) (μ.E_congr fun x hx => ?_) (sum_congr rfl fun j _ => ?_)
  · rw [sample_eq ho hx (fun _ => hx)]
  · refine μ.E_congr fun y hy => μ.E_congr fun x hx => ?_
    rw [sample_swapped ho hx hy]

omit [DecidableEq J] [Fintype J] in
lemma sample_component (j : J) (x : X) (hx : 0 < μ x) (y : X) (hy : 0 < μ y) :
    vnorm (f j x y) ≤ b.B₁ := by
  rw [← (ho j).eq x hx y hy]
  exact (((ho j).op x hx).eval ((ho j).wBound y hy)).trans (by rw [mul_one])

end Scenario
end LogRank.ScaleModel
