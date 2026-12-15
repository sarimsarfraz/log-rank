module
public import LogRank.TangentQuantum.Mask

/-! Two matrices of matched spectral coefficients, with uniform operator estimates. -/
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


def coordinates (t : Signal μ V) (s : Signal μ S) (J : Matrix (U × S) V ℝ) :
    Matrix V (U × S) ℝ := Matrix.of fun i z =>
  (rowBlock J z.1 *ᵥ axis t i) ⬝ᵥ axis s z.2

def Bands.bridge (u : Signal μ U) : Matrix V (U × S) ℝ :=
  B.mask (Matrix.of fun i z => (√(mass s z.2))⁻¹ * edge t s u i z.2 z.1)

def Bands.flux (J : Matrix (U × S) V ℝ) : Matrix V (U × S) ℝ :=
  B.mask (Matrix.of fun i z => mass t i * (mass s z.2)⁻¹ * coordinates t s J i z)

lemma axes_op (s : Signal μ S) : Op (axes s).U 1 := by
  apply Op.of_small
  intro v
  rw [← quad_gram,Frame.left,quad_one]

lemma coordinates_op (t : Signal μ V) (s : Signal μ S)
    (h : Op J b) : Op (coordinates t s J) b := by
  have he : coordinates t s J =
      ((axes t).Uᵀ * Jᵀ * ((1 : Mat U) ⊗ₖ (axes s).U)) := by
    ext i z
    change (rowBlock J z.1 *ᵥ axis t i) ⬝ᵥ axis s z.2 = _
    simp [mulVec,dotProduct,rowBlock,axis,Matrix.mul_apply,Matrix.one_apply,ite_mul,
      Matrix.col,mul_comm,Fintype.sum_prod_type]
  rw [he]
  exact ((axes_op t).transpose.on_left h.transpose).on_right
    (by simpa only [one_mul] using (Op.one U).kron (axes_op s))

lemma Bands.bridge_entry (u : Signal μ U) (i : V) (a : U) (j : S) :
    B.bridge u i (a,j) = if B.keep i j then
      (√(mass s j))⁻¹ * edge t s u i j a else 0 := rfl

lemma Bands.transition (u : Signal μ U) (i : V) (a : U) (j : S) :
    B.bridge u i (a,j) = if B.keep i j then
      μ.E (fun x => wave t i x * u.v x a * wave s j x) else 0 := by
  rw [B.bridge_entry,edge,coef,← Law.E_mul_left]
  congr 1
  exact μ.E_congr fun _ _ => by unfold wave; ring

lemma Bands.bridge_formula (h : Lift t s u J) (i : V) (a : U) (j : S) :
    B.bridge u i (a,j) = if B.keep i j then
      √(mass t i) * (√(mass s j))⁻¹ * coordinates t s J i (a,j) else 0 := by
  rw [B.bridge_entry,h.edge]
  simp only [coordinates, Matrix.of_apply]
  split <;> ring

lemma Bands.mass_le (hd : 0 < d) {r : B.I} {i : V} (hi : i ∈ B.left r) :
    mass t i ≤ (M/d) * B.low r := by
  rw [div_mul_eq_mul_div,le_div_iff₀ hd,mul_comm]
  exact B.upper r i hi

lemma Bands.bridge_op (hd : 0 < d) (hm : 0 < M) (h : Lift t s u J) (hj : Op J b) :
    Op (B.bridge u) (√(M/d)*b) := by
  refine B.masked (coordinates t s J) _ (fun i => √(mass t i))
    (fun j => (√(mass s j))⁻¹) (fun r => √((M/d)*B.low r)) (by positivity)
    (coordinates_op _ _ hj) (B.bridge_formula h) ?_ ?_
  · intro r i hi
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (B.mass_le hd hi)
  · intro r j hj'
    have hp := B.rpos hj'
    rw [abs_of_nonneg (by positivity),← div_eq_mul_inv,
      div_le_iff₀ (by positivity), ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (B.lower r j hj') (by positivity))

lemma Bands.flux_op (hd : 0 < d) (hm : 0 < M) (hj : Op J b) :
    Op (B.flux J) ((M/d)*b) := by
  refine B.masked (coordinates t s J) _ (mass t)
    (fun j => (mass s j)⁻¹) (fun r => M/d * B.low r) (by positivity)
    (coordinates_op _ _ hj) (fun _ _ _ => rfl) ?_ ?_
  · intro r i hi
    rw [abs_of_nonneg (mass_nn t i)]
    exact B.mass_le hd hi
  · intro r j hj'
    have hp := B.rpos hj'
    have hw := B.pos r
    rw [abs_of_nonneg (by positivity),← div_eq_mul_inv,div_le_iff₀ hp]
    exact mul_le_mul_of_nonneg_left (B.lower r j hj') (by positivity)

end LogRank.TangentQuantum
