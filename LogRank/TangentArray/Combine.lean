module
public import LogRank.TangentArray.Decode

/-! Recombination of independent low-dimensional approximations by degree. -/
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

def combine (Z : Fin (n+1) → X → Matrix (U × Mono W n) V ℝ) (x : X) :=
  ∑ i, part i.val (Z i x)

omit [Fintype V] [Fintype X] in
lemma part_combine (Z : Fin (n+1) → X → Matrix (U × Mono W n) V ℝ) (x : X)
    (j : Fin (n+1)) : part j (combine Z x) = part j (Z j x) := by
  ext i v
  rw [part,part,TangentFock.slice_entry,TangentFock.slice_entry]
  by_cases h : i.2.deg = j
  · have h' (k : Fin (n+1)) : j.val = k.val ↔ j = k := Fin.ext_iff.symm
    simp [combine,Matrix.sum_apply,part,TangentFock.slice_entry,h,h']
  simp [h]

lemma part_contract (j : ℕ) (R : Matrix (U × Mono W n) V ℝ) :
    fnorm (part j R) ≤ fnorm R := slice_le _ _ _

lemma difference (j : ℕ) (Y Z : Matrix (U × Mono W n) V ℝ) :
    fnorm (part j (Y-Z)) ≤ fnorm (part j Y - Z) := by
  have he : part j (Y-Z) = part j (part j Y - Z) := by
    ext i v
    by_cases h : i.2.deg = j <;>
      simp [part,TangentFock.slice_entry,Matrix.sub_apply,h]
  rw [he]
  exact part_contract _ _

omit [Fintype X] in
lemma glued_error (Z : Fin (n+1) → X → Matrix (U × Mono W n) V ℝ) (x : X)
    (Y : Matrix (U × Mono W n) V ℝ)
    (he : ∀ i : Fin (n+1), fnorm (part i Y - Z i x) ≤ r) :
    fnorm (Y - combine Z x) ≤ ((n:ℝ)+1)*r := by
  have ht := fnorm_total (fun i : Fin (n+1) => part i (Y - combine Z x))
  rw [part_all] at ht
  refine ht.trans ((sum_le_sum (g := fun _ => r) ?_).trans_eq (by simp))
  intro i _
  have eq : part i (Y - combine Z x) = part i (Y - Z i x) := by
    have he' (B : Matrix (U × Mono W n) V ℝ) : part i (Y-B) = part i Y - part i B :=
      Matrix.mul_sub _ _ _
    rw [he',he',part_combine]
  rw [eq]
  exact (difference _ _ _).trans (he i)

end LogRank.TangentArray
