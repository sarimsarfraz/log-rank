module
public import LogRank.TangentArray.Combine

/-! Applying the normalized compression estimate to each coefficient array. -/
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

abbrev CoordsA (p : Plan) (K : ℝ) (D l : ℕ) (μ : Law X) (F : X → Matrix (Mono W p.n) V ℝ)
    (j : Fin (p.n+1)) :=
  Storage μ (fun x => coords (grade j (F x))) (cap p K D l j)

abbrev CoordsB (p : Plan) (K : ℝ) (P : Mat (V × V)) (μ : Law X)
    (F : X → Matrix (Mono W p.n) V ℝ) (k : Fin (2*p.n+1)) :=
  Storage μ (fun x => coords (grade k (bad P (F x)))) (K^p.D₀)

abbrev CoordsX (p : Plan) (K : ℝ) (D : ℕ) (μ : Law X) (F : X → Matrix (Mono W p.n) V ℝ) :=
  Storage μ (fun x => coords (F x)) (total p K D)

def Piece (p : Plan) (K : ℝ) (D l : ℕ) (ν : Law X) (A : Matrix (X × U) X ℝ)
    (F : X → Matrix (Mono W p.n) V ℝ) (j : Fin (p.n+1))
    (Z : X → Matrix (U × Mono W p.n) V ℝ) : Prop :=
  Width ν (fun x => coords (Z x)) (quota p K D (j+1)) ∧
    ∀ x, 0 < ν x →
      fnorm (Z x) ≤ fnorm (part j (forward A F x)) ∧
      fnorm (part j (forward A F x)) ≤ p.G * √(p.a l j) ∧
      fnorm (part j (forward A F x) - Z x) ≤ p.ε₁

theorem exists_piece (q : Checks p K C₀ C D L₀ L B H J') (hk : 2 ≤ K) (hl : l ≤ p.N*p.T)
    (h : Control p K D l P μ F) (ht : Supported μ A)
    {j : Fin (p.n+1)} {t : CoordsA p K D l μ F j}
    (ha : Approx p K ν A (t.unitField (√(p.a l j)))) :
    ∃ Z, Piece p K D l ν A F j Z := by
  have hj : j.val ≤ p.n := by omega
  have hle : √(p.a l j) ≤ p.H := sqrt_le_iff.mpr ⟨q.H_pos.le,q.a_le hl hj⟩
  obtain ⟨z,hz,he⟩ := decode_projection q hk ht (sqrt_nonneg _) hle (h.bound_a hj)
    (cap_le q hk hl j) ha
  refine ⟨fun x => unroll (z x),width_unroll hz,fun x hx => ?_⟩
  have hu := action_bound ht (sqrt_nonneg _) (h.bound_a hj) ha hx
  have hv := he x hx
  have eq : part j (forward A F x) =
      unroll (action A (fun i => coords (grade j (F i))) x) := (forward_grade A F x j).symm
  rw [eq]
  exact ⟨by rw [unroll_norm,unroll_norm]; exact hv.1,
    by rw [unroll_norm]; exact hu,
    by rw [← packed_norm,pack_sub,pack_unroll,pack_unroll]; exact hv.2⟩

lemma bad_action (h : Control p K D l P μ F) (ht : Supported μ A)
    {k : Fin (2*p.n+1)} {t : CoordsB p K P μ F k}
    (ha : Approx p K ν A (t.unitField (√(p.b l k)))) {x : X} (hx : 0 < ν x) :
    fnorm (part k (forward A (fun t => bad P (F t)) x)) ≤ p.G * √(p.b l k) := by
  rw [← forward_grade,← packed_norm,forward_pack]
  exact action_bound ht (sqrt_nonneg _) (h.bound_b (by omega)) ha hx

end LogRank.TangentArray
