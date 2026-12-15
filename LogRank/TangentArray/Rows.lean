module
public import LogRank.TangentArray.Pieces

/-! The assembled rows preserve the dimension, norm and top-degree conditions. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArray
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open TangentSeed TangentFock TangentSpan TangentQuantum ScaleTransfer
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X U V W I J : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype W] [Fintype I]
    [Fintype J] {μ ν : Law X} {f : X → V → ℝ} {g : X → W → ℝ} {r s c : ℝ}
    {A : Matrix (X × U) X ℝ} {n j : ℕ}

open TangentBudget
open TangentCoarse (rate)
variable {p : Plan} {K C₀ C : ℝ} {D L₀ L B H J' l j k : ℕ}

open TangentPoint

variable {F : X → Matrix (Mono W p.n) V ℝ} {P : Mat (V × V)}

variable {m : ℕ} {R : X → Matrix (U × Mono W p.n) V ℝ}

variable {Z : Fin (p.n+1) → X → Matrix (U × Mono W p.n) V ℝ}
    (hz : ∀ i, Piece p K D l ν A F i (Z i))
include hz

lemma combine_space (hj : j < p.n) :
    Width ν (fun x => coords (part j (combine Z x))) (quota p K D (j+1)) := by
  let i : Fin (p.n+1) := ⟨j,by omega⟩
  have hw := Width.rows (TangentFock.cut (fun r : U × Mono W p.n => r.2.deg) j) (hz i).1
  apply hw.congr
  intro x _
  exact congrArg coords (part_combine Z x i)

lemma combine_short (q : Checks p K C₀ C D L₀ L B H J') (hk : 2 ≤ K)
    (hl : l ≤ p.N*p.T) (h : Control p K D l P μ F) (ht : Supported μ A)
    (x : X) (hx : 0 < ν x) : Short (combine Z x) := by
  let i : Fin (p.n+1) := Fin.last _
  have he : part i (forward A F x) = 0 := by
    rw [← forward_grade]
    exact ht.forward_zero (h.top q hk hl) x
  have ha := ((hz i).2 x hx).1
  rw [he,fnorm_zero.mpr rfl] at ha
  have hb : Z i x = 0 := fnorm_zero.mp (le_antisymm ha (fnorm_nn _))
  apply top_short
  change part i (combine Z x) = 0
  rw [part_combine,hb]
  exact Matrix.mul_zero _

lemma combine_norm (hj : j ≤ p.n) (x : X) (hx : 0 < ν x) :
    fnorm (part j (combine Z x)) ≤ p.G * √(p.a l j) := by
  let i : Fin (p.n+1) := ⟨j,by omega⟩
  obtain ⟨h,h',_⟩ := (hz i).2 x hx
  change fnorm (part i (combine Z x)) ≤ _
  rw [part_combine]
  exact (part_contract _ _).trans (h.trans h')

lemma combine_error (x : X) (hx : 0 < ν x) :
    fnorm (forward A F x - combine Z x) ≤ ((p.n:ℝ)+1)*p.ε₁ :=
  glued_error Z x _ (fun i => ((hz i).2 x hx).2.2)

end LogRank.TangentArray
