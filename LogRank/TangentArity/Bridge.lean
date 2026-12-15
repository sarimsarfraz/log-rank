module
public import LogRank.TangentArity.CopyInformation
public import LogRank.TangentArity.Price
public import LogRank.TangentArity.Insertion

/-!
# From the right boundary to a single recurrence step

The remaining inputs are an orthogonal output map fixing repeated states,
a mark correction of small mean cost, and the right-edge moment estimate.
-/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity
open Real Finset ScaleTransfer ScaleTransfer.Coord
open Entropy PowersEntropy CubePower Matrix
open PowersBlocks PowersBlocks.Second
open scoped Classical Matrix

variable {X ι κ B : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype B]
  [DecidableEq ι] [DecidableEq κ] {μ : Law X}
  {a : Signal μ ι} {b : Signal μ κ}
  {r k S C c : ℝ} {n m : ℕ}

def Moment (D : Mat (Fin n → ι)) (b : Signal μ ι) (A : ℂ → Matrix ι ι ℂ) (C : ℝ) :=
  ∀ z : ℂ, z.re = 1 →
    μ.E (fun x => cnorm (opC D (pw n (A z *ᵥ lift (b.v x))))^2) ≤ exp (2*C)

theorem counted_insertion (a : Signal μ ι) (b : Signal μ κ)
    {J : Type} [Fintype J]
    (D : Mat (Fin n → ι × κ)) (T : Mat (ι × κ))
    (F : Measurement J (ι × κ)) (G : Measurement B (ι × κ))
    (w : J → ℝ) (d : B → ℝ)
    (hf : ∀ x, 0 < μ x → Dᵀ *ᵥ ((a.prod b).copies n).v x = ((a.prod b).copies n).v x)
    (ht : ∀ x, 0 < μ x → Tᵀ *ᵥ (a.prod b).v x = (a.prod b).v x)
    (hr : Moment D (a.independent b) (insertMap T F G w d) C) :
    let R := (a.prod b).ensemble.state
    2*(n * ((F.law R).E w + (G.law R).E d)) ≤
      ((a.prod b).copies n).ensemble.state.rel ((a.independent b).copies n).ensemble.state + 2*C := by
  intro R
  have hh := tensor_strip D (a.prod b) (a.independent b) (support_copies a b n) hf
    (insert_strip T F G w d)
    (fun x hx => insert_zero _ _ _ _ _ _ (ht x hx))
    (fun x => alteration F w ((a.prod b).v x) + alteration G d ((a.prod b).v x))
    (fun x hx => insert_deriv _ _ _ _ _ _ (ht x hx))
    (fun _ hz x hx => insert_left _ _ _ _ _ _ ((a.prod b).unit x hx) (ht x hx) hz) hr
  rw [Law.E_add, mean_alteration F w (a.prod b), mean_alteration G d (a.prod b)] at hh
  exact hh

def pin (a : Signal μ ι) (m : ℕ) (r S : ℝ) :=
  meter (a.prod (a.copies m)).ensemble.state (bandWidth r S)

theorem Scope.step (h : Scope a r k S) (hm : (m:ℝ)+1 ≤ S) (hi : a.ensemble.Isotropic 2)
    (D : Mat (Fin n → ι × (Fin m → ι))) (T : Mat (ι × (Fin m → ι)))
    (G : Measurement B (ι × (Fin m → ι))) (d : B → ℝ)
    (hf : ∀ x, 0 < μ x →
      Dᵀ *ᵥ ((a.prod (a.copies m)).copies n).v x = ((a.prod (a.copies m)).copies n).v x)
    (ht : ∀ x, 0 < μ x → Tᵀ *ᵥ (a.prod (a.copies m)).v x = (a.prod (a.copies m)).v x)
    (hr : Moment D (a.independent (a.copies m)) (insertMap T (pin a m r S) G score d) C)
    (hd : -1 ≤ (G.law (a.prod (a.copies m)).ensemble.state).E d)
    (hc : 2*C + 2*n*(log (2*(meanLimit r S+1))+7) ≤ c*n) :
    Step (E a) n m c := by
  have hu := counted_insertion a (a.copies m) D T (pin a m r S) G score d hf ht hr
  dsimp only at hu
  rw [divergence] at hu
  have hp := h.price hm hi
  change a.II (a.copies m) ≤ ((pin a m r S).law _).E score + _ + _ at hp
  rw [Step,E_increment]
  linarith only [hu,hc,mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) n)]

end LogRank.TangentArity

