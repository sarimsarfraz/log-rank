module
public import LogRank.TangentArity.MatrixEntry

/-! A matrix interpolation criterion with pure-state boundary estimates. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity
open Real Finset ScaleTransfer ScaleTransfer.Coord
open Entropy PowersEntropy CubePower Matrix
open scoped Classical Matrix

variable {X Y I J K : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
  {μ : Law X} {ν : Law Y}

def OnStrip (B : ℂ → Matrix I J ℂ) := ∀ i j, Strip (fun z => B z i j)

namespace OnStrip

omit [Fintype I] [Fintype J] in
lemma const (A : Matrix I J ℂ) : OnStrip (fun _ => A) := fun _ _ => Strip.const _

omit [Fintype I] in
lemma mul {A : ℂ → Matrix I J ℂ} {B : ℂ → Matrix J K ℂ} (ha : OnStrip A) (hb : OnStrip B) :
    OnStrip (fun z => A z * B z) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Strip.sum _ (fun k => (ha i k).mul (hb k j)) _

omit [Fintype I] in
lemma action {B : ℂ → Matrix I J ℂ} (hb : OnStrip B) (v : J → ℂ) (i : I) :
    Strip (fun z => (B z *ᵥ v) i) :=
  Strip.sum _ (fun j => (hb i j).mul (Strip.const (v j))) univ

lemma test {B : ℂ → Matrix I J ℂ} (hb : OnStrip B) (u : I → ℂ) (v : J → ℂ) :
    Strip (fun z => u ⬝ᵥ (B z *ᵥ v)) :=
  Strip.sum _ (fun i => (Strip.const (u i)).mul (hb.action v i)) univ

end OnStrip

variable [DecidableEq I]

theorem matrix_strip (a : Signal μ I) (b : Signal ν I)
    (hac : a.ensemble.state.AC b.ensemble.state)
    {B : ℂ → Matrix I I ℂ} (hB : OnStrip B)
    (h₀ : ∀ x, 0 < μ x → (B 0)ᵀ *ᵥ lift (a.v x) = lift (a.v x))
    {d : ℂ}
    (hd : HasDerivAt (fun z => meanC μ (fun x => lift (a.v x) ⬝ᵥ B z *ᵥ lift (a.v x))) d 0)
    {c : ℝ}
    (hl : ∀ z : ℂ, z.re = 0 → ∀ x, 0 < μ x → cnorm ((B z)ᵀ *ᵥ lift (a.v x)) ≤ 1)
    (hr : ∀ z : ℂ, z.re = 1 →
      ν.E (fun y => cnorm (B z *ᵥ lift (b.v y))^2) ≤ exp (2*c)) :
    2*d.re ≤ a.ensemble.state.rel b.ensemble.state + 2*c := by
  let R := a.ensemble.state
  let Z := b.ensemble.state
  let g (p : I × I) (z : ℂ) := entry R Z (B z) p
  refine interpolate R Z hac g (fun p => hB.test _ _) (entry_zero a Z _ h₀)
    (d := d) ?_ ?_ ?_
  · rw [entry_average a Z B]
    exact hd
  · intro z hz
    refine (entry_left_sum a Z (B z)).trans_le ?_
    exact μ.E_le_of_forall_le fun x hx =>
      (pow_le_pow_left₀ (cnorm_nn _) (hl z hz x hx) 2).trans_eq (one_pow _)
  · exact fun z hz => (entry_right_sum R b (B z)).trans_le (hr z hz)

lemma derivative_meanC (μ : Law X) (g : X → ℂ → ℂ) (d : X → ℂ)
    (h : ∀ x, 0 < μ x → HasDerivAt (g x) (d x) 0) :
    HasDerivAt (fun z => meanC μ (fun x => g x z)) (meanC μ d) 0 := by
  refine HasDerivAt.fun_sum (A := fun x z => (μ x : ℂ)*g x z) (fun x _ => ?_)
  rcases (μ.nn x).eq_or_lt with hx|hx
  · simp only [← hx,Complex.ofReal_zero,zero_mul]
    exact hasDerivAt_const _ _
  · exact (h x hx).const_mul _

end LogRank.TangentArity

