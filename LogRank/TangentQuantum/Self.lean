module
public import LogRank.TangentQuantum.Kernel

/-! Exact diagonal self-test of the tangent against its mark. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

variable [DecidableEq V] [DecidableEq S] {t : Signal μ V} {s : Signal μ S}
  {u : Signal μ U} {J : Matrix (U × S) V ℝ} {d M b : ℝ} (B : Bands t s d M)


lemma Bands.pair_one (u : Signal μ U) (a : U) (i : V) (j : S) :
    μ.E (fun x => μ.E fun y => B.bridge u i (a,j) * wave t i y * wave s j x *
      ((s.v x ⬝ᵥ s.v y) * u.v y a)) =
      if B.keep i j then edge t s u i j a ^ 2 else 0 := by
  rw [Law.E_comm]
  have hx (y : X) : μ.E (fun x => B.bridge u i (a,j) * wave t i y * wave s j x *
      ((s.v x ⬝ᵥ s.v y) * u.v y a)) =
      (B.bridge u i (a,j) * √(mass s j)) * (wave t i y * (u.v y a * coord s j y)) := by
    calc
      _ = (B.bridge u i (a,j) * wave t i y * u.v y a) *
          coef s (fun x => s.v x ⬝ᵥ s.v y) j := by
        rw [coef,← Law.E_mul_left]
        exact μ.E_congr fun _ _ => by ring
      _ = _ := by rw [coef_dot,coord,dotProduct_comm (axis s j)]; ring
  simp only [hx,Law.E_mul_left]
  change B.bridge u i (a,j) * √(mass s j) * edge t s u i j a = _
  rw [B.bridge_entry]
  split
  next h =>
    obtain ⟨r,_,hr⟩ := h
    have hp : 0 < √(mass s j) := Real.sqrt_pos.mpr (B.rpos hr)
    field_simp
  · ring

lemma Bands.pair_total (u : Signal μ U) :
    μ.E (fun x => ∑ a, μ.E fun y => B.kernel u a x y * ((s.v x ⬝ᵥ s.v y) * u.v y a)) =
    B.test u := by
  simp only [Bands.kernel, Finset.sum_mul, E_finset]
  rw [Bands.test,← B.sum_keep (coupling t s u),sum_comm]
  exact sum_congr rfl fun i _ => by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    simp only [B.pair_one, coupling]
    by_cases hf : B.keep i j <;> simp [hf]

lemma Bands.self_test (u : Signal μ U) (hd : d = Fintype.card U) (hu : 0 < d)
    (hh : 0.0001 ≤ B.test u) :
    0.06 ≤ (μ.E fun x => ∑ i, TangentQuantum.action (B.operator u) u.v x (i,i)) /
      √(Fintype.card U : ℝ) := by
  simp only [Bands.action,← Finset.mul_sum, Law.E_mul_left, B.pair_total,← hd]
  rw [mul_comm 1000, mul_assoc, mul_div_cancel_left₀ _ (by positivity)]
  linarith

end LogRank.TangentQuantum
