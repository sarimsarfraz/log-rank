module
public import LogRank.TangentQuantum.Bridge

/-! A finite spectral kernel on labels, with support on the input law. -/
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


def Bands.kernel (u : Signal μ U) (a : U) (x y : X) : ℝ :=
  ∑ i, ∑ j, B.bridge u i (a,j) * wave t i y * wave s j x

def Bands.operator (u : Signal μ U) : Matrix (X × U) X ℝ :=
  Matrix.of fun z y => (1000 * √d) * μ y * B.kernel u z.2 z.1 y * (s.v z.1 ⬝ᵥ s.v y)

lemma Bands.support (u : Signal μ U) (x : X) (a : U) (y : X) (hy : μ y = 0) :
    B.operator u (x,a) y = 0 := by simp [operator,hy]

omit [Fintype Y] in
lemma Bands.action (u : Signal μ U) (g : X → Y → ℝ) (x : X) (a : U) (v : Y) :
    TangentQuantum.action (B.operator u) g x (a,v) = (1000 * √d) *
      μ.E (fun y => B.kernel u a x y * ((s.v x ⬝ᵥ s.v y) * g y v)) := by
  simp only [TangentQuantum.action,Bands.operator,Matrix.of_apply,Law.E,Finset.mul_sum,mul_assoc]

omit [Fintype Y] in
lemma Bands.action_sum (u : Signal μ U) (g : X → Y → ℝ) (x : X) (a : U) (v : Y) :
    TangentQuantum.action (B.operator u) g x (a,v) = (1000 * √d) *
      ∑ j, s.v x j * μ.E (fun y => B.kernel u a x y * (s.v y j * g y v)) := by
  rw [B.action]
  simp only [dotProduct, Finset.sum_mul, Finset.mul_sum, E_finset, ← Law.E_mul_left]
  exact sum_congr rfl fun _ _ => μ.E_congr fun _ _ => by ring

lemma Bands.kernel_coef (u : Signal μ U) (f : X → ℝ) (a : U) (x : X) :
    μ.E (fun y => B.kernel u a x y * f y) =
      ∑ j, wave s j x * ((B.bridge u)ᵀ *ᵥ coef t f) (a,j) := by
  simp only [kernel,coef,mulVec,dotProduct,transpose_apply,Finset.sum_mul,Finset.mul_sum,
    E_finset,← Law.E_mul_left]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => μ.E_congr fun _ _ => by ring

lemma Bands.kernel_pair (u : Signal μ U) (f g : X → ℝ) (a : U) :
    μ.E (fun x => f x * μ.E (fun y => B.kernel u a x y * g y)) =
      ∑ i, ∑ j, B.bridge u i (a,j) * coef s f j * coef t g i := by
  simp only [kernel_coef, mulVec,dotProduct,transpose_apply,Finset.mul_sum,E_finset]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [show coef s f j = μ.E (fun x => wave s j x * f x) from rfl,
    ← Law.E_mul_left, ← Law.E_mul_right]
  exact μ.E_congr fun _ _ => by ring

lemma Bands.pair (u : Signal μ U) (f g : X → ℝ) (a : U) :
    μ.E (fun x => f x * μ.E (fun y => B.kernel u a x y * g y)) =
      ∑ r, μ.E fun z => u.v z a * part s (B.right r) f z * part t (B.left r) g z := by
  rw [B.kernel_pair]
  simp only [transition,ite_mul,zero_mul]
  rw [B.sum_keep]
  refine sum_congr rfl fun r _ => ?_
  simp only [part,Finset.mul_sum,Finset.sum_mul,E_finset]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
    rw [← Law.E_mul_right,← Law.E_mul_right]
    exact μ.E_congr fun _ _ => by ring

end LogRank.TangentQuantum
