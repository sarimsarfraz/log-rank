module
public import LogRank.TangentArray.Rows

/-! The product rule on one field controls all projected grades at once. -/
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

variable (q : Checks p K C₀ C D L₀ L B H J') (hl : l ≤ p.N*p.T) (hp : Small P)
    (h : Control p K D l P μ F) (ht : Supported μ A)
    {t : CoordsX p K D μ F} {x : X}
include q hl hp h ht

lemma product_error (hx : 0 < μ x)
    (hle : vnorm (leibniz A (t.unitField p.H) (t.unitField p.H) x) ≤ p.G * (m:ℝ)^(-0.225:ℝ))
    (he : fnorm (forward A F x - R x) ≤ ((p.n:ℝ)+1)*p.ε₁) :
    fnorm (forward A (fun t => bad P (F t)) x - firstOrder P (F x) (R x)) ≤ fee p m := by
  have hd := (decoded_defect ht q.H_pos.le (h.bounded q hl) t hx).trans
    (mul_le_mul_of_nonneg_right hle (sq_nonneg _))
  have hy := h.norm q hl x hx
  refine (first_estimate hp A F (R x) x).trans ?_
  unfold fee
  apply mul_le_mul_of_nonneg_left _ (TangentResidual.productBound_pos _).le
  exact add_le_add hd (mul_le_mul (mul_le_mul_of_nonneg_left hy (by norm_num)) he
    (fnorm_nn _) (by have := q.H_pos; positivity))

lemma first_bound {k : Fin (2*p.n+1)} {b : CoordsB p K P μ F k}
    (hb : Approx p K ν A (b.unitField (√(p.b l k)))) (hx : 0 < μ x) (hx' : 0 < ν x)
    (hle : vnorm (leibniz A (t.unitField p.H) (t.unitField p.H) x) ≤ p.G * (m:ℝ)^(-0.225:ℝ))
    (he : fnorm (forward A F x - R x) ≤ ((p.n:ℝ)+1)*p.ε₁) :
    fnorm (part k (firstOrder P (F x) (R x))) ≤ p.G * √(p.b l k) + fee p m :=
  (part_le k).trans (add_le_add (bad_action h ht hb hx') (product_error q hl hp h ht hx hle he))

theorem realize (hk : 2 ≤ K) (hs : Shift μ ν c)
    {a : ∀ i, CoordsA p K D l μ F i} {b : ∀ k, CoordsB p K P μ F k}
    (ha : ∀ i, Approx p K ν A ((a i).unitField (√(p.a l i))))
    (hb : ∀ k, Approx p K ν A ((b k).unitField (√(p.b l k))))
    (hle : ∀ x, 0 < ν x →
      vnorm (leibniz A (t.unitField p.H) (t.unitField p.H) x) ≤ p.G * (m:ℝ)^(-0.225:ℝ)) :
    ∃ R, Update p K D l m P ν F R ∧
      ∀ x, 0 < ν x → fnorm (forward A F x - R x) ≤ ((p.n:ℝ)+1)*p.ε₁ := by
  obtain ⟨Z,hz⟩ := Classical.axiomOfChoice (fun i : Fin (p.n+1) =>
    exists_piece (j := i) (t := a i) q hk hl h ht (ha i))
  refine ⟨combine Z,⟨fun j => combine_space (j := j) hz,combine_short hz q hk hl h ht,
    fun j => combine_norm (j := j) hz,?_⟩,combine_error hz⟩
  intro k hk x hx
  let i : Fin (2*p.n+1) := ⟨k,by omega⟩
  exact first_bound (t := t) (R := combine Z) (k := i) (b := b i) q hl hp h ht (hb i) (hs.support hx) hx (hle x hx) (combine_error hz x hx)

end LogRank.TangentArray
