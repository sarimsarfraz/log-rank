module
public import LogRank.TangentArray.Realize
public import LogRank.TangentPoint.Main

/-! One tangent trial updates all the coefficient invariants. -/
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

open TangentCoarse (Trial gain)
variable {Y : Type} [Fintype Y] {y : X → Y → ℝ} {Z : X → U × Y → ℝ}
    {a : ℝ} {z : Matrix (X × U) X ℝ → X → ℝ}

/-- A lower bound and a second moment for the scalar pairing under every trial program. -/
def Pairing (p : Plan) (K : ℝ) (B : ℕ) (μ : Law X) (y : X → Y → ℝ)
    (Z : X → U × Y → ℝ) (z : Matrix (X × U) X ℝ → X → ℝ) : Prop :=
  ∀ (η : Law X) (W : Matrix (X × U) X ℝ), Change μ η (K^(2*rate)) → Supported μ W →
    gain K p.D₀ p.δ B ≤ η.E (fun x => Z x ⬝ᵥ action W y x) →
    rms η (action W y) ≤ 3*p.G₀/2 → Growth p η W y →
    3*p.w ≤ η.E (z W) ∧ η.E (fun x => z W x ^ 2) ≤ (3*p.G₀)^2

/-- The law changes once and all auxiliary estimates hold for the same tangent. -/
theorem trial (q : Checks p K C₀ C D L₀ L B H J') (hk : 2 ≤ K) (hl : l ≤ p.N*p.T)
    (hp : Small P) (h : Control p K D l P μ F)
    (hm : p.possible B m) (hu : K^rate ≤ (Fintype.card U:ℝ))
    (ht : Trial ν y Z K p.D₀ p.δ p.σ a C m L B H) (hs : Change ν μ (K^(a-17*p.σ)))
    (hY : (Fintype.card Y:ℝ) ≤ K^p.D₀) (hy : Bdd μ y 1) (hz : Pairing p K B μ y Z z) :
    ∃ (τ : Law X) (A : Matrix (X × U) X ℝ) (R : X → Matrix (U × Mono W p.n) V ℝ),
      Change μ τ (p.toll K) ∧ Supported μ A ∧
      Control p K D (l+1) P τ (fun x => step p.s (F x) (R x)) ∧
      ∀ x, 0 < τ x → p.w ≤ z A x ∧ vnorm (action A y x) ≤ p.G/2 ∧
        Short (R x) ∧ fnorm (forward A F x - R x) ≤ ((p.n:ℝ)+1)*p.ε₁ := by
  let u (i : Fin (p.n+1)) : CoordsA p K D l μ F i := (h.span i.val (by omega)).storage
  let v (i : Fin (2*p.n+1)) : CoordsB p K P μ F i := (h.width_bad q hk hl i.val).storage
  let t : CoordsX p K D μ F := (h.width q hk hl).storage
  let E : Fin (p.n+1) ⊕ Fin (2*p.n+1) → Type :=
    Sum.elim (fun i => (u i).space) (fun i => (v i).space)
  let inst : ∀ i, Fintype (E i) := fun
    | .inl i => (u i).finite
    | .inr i => (v i).finite
  let f : ∀ i, X → E i → ℝ := fun
    | .inl i => (u i).unitField (√(p.a l i))
    | .inr i => (v i).unitField (√(p.b l i))
  have hI : (Fintype.card (Fin (p.n+1) ⊕ Fin (2*p.n+1)):ℝ) ≤ 4*((p.n:ℝ)+1) := by
    simp only [Fintype.card_sum,Fintype.card_fin]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) p.n]
  have hE : ∀ i, (Fintype.card (E i):ℝ) ≤ K^p.D₀ := by
    rintro (i|i)
    · exact (u i).size.trans (grade_le q hk hl _)
    exact (v i).size
  have hf : ∀ i, Bdd μ (f i) 1 := by
    rintro (i|i)
    · exact (u i).unit_bound (sqrt_nonneg _) (h.bound_a (by omega))
    exact (v i).unit_bound (sqrt_nonneg _) (h.bound_b (by omega))
  have hg := t.unit_bound q.H_pos.le (h.bounded q hl)
  obtain ⟨τ,A,hτ,hs',hall,hap⟩ := pointwise (E := E) q hk hm hu ht hs hY hy f
    (t.unitField p.H) z hI hE hf (t.size.trans (total_le q hk)) hg hz
  obtain ⟨R,hr,he⟩ := realize (t := t) (a := u) (b := v) q hl hp h hs' hk hτ
    (fun i => hap (.inl i)) (fun i => hap (.inr i)) (fun x hx => (hall x hx).2.2)
  refine ⟨τ,A,R,hτ,hs',hr.advance (h.shift hτ) q hl hm hp,fun x hx => ?_⟩
  exact ⟨(hall x hx).1,(hall x hx).2.1,hr.short x hx,he x hx⟩

end LogRank.TangentArray
