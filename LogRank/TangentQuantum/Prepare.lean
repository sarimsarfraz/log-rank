module
public import LogRank.TangentQuantum.Gains
public import LogRank.TangentQuantum.Relative
public import LogRank.TangentQuantum.Remainder

/-! Small coherent realizations at the internal scale, and uniform control of tests. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


namespace Budget
variable {K D e σ b T δ C : ℝ} {m n : ℕ} (p : Budget K D e σ b T δ m n)
include p
local notation "N" => size K D e m T δ
local notation "R" => testSize K D e m T δ
local notation "Q" => (N + 1/σ)


lemma card_word {P : Type} [Fintype P] (hp : (Fintype.card P : ℝ) ≤ K^D) :
    (Fintype.card (Fin m → P) : ℝ) ≤ K^(D*m) := by
  rw [Fintype.card_fun,Fintype.card_fin, Nat.cast_pow,Real.rpow_mul_natCast p.kp.le]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) hp _

lemma program_copies (a : Signal μ P) (hu : 0 < Fintype.card U)
    (hU : (Fintype.card U : ℝ) ≤ K^D) (hY : (Fintype.card Y : ℝ) ≤ K^D)
    (hP : (Fintype.card P : ℝ) ≤ K^D) (hS : Scalar μ K e (a.copies m).v)
    (hSS : Scalar μ K e ((a.copies m).prod (a.copies m)).v) :
    Program U Y (a.copies m) (a.copies m).v K e (width D e) m :=
  p.internal.program p.internal_threshold hu hU hY (p.card_word hP) _ _ (signal_bdd _)
    hSS (fun B hb => hS B hb)

lemma physical : K^D ≤ K^(2*D) :=
  Real.rpow_le_rpow_of_exponent_le (by linarith only [p.base]) (by linarith only [p.dim])

lemma product_card (hU : (Fintype.card U : ℝ) ≤ K^D) (hY : (Fintype.card Y : ℝ) ≤ K^D) :
    (Fintype.card (U × Y) : ℝ) ≤ K^(2*D) := by
  rw [Fintype.card_prod,Nat.cast_mul,two_mul,Real.rpow_add p.kp]
  exact mul_le_mul hU hY (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hU)

lemma control (hop : Operator C n) {u : Signal μ U}
    (hu : 0 < Fintype.card U) (hU : (Fintype.card U : ℝ) ≤ K^D)
    (hd : Dilute μ u.v (K^(-σ))) (hs : Scalar μ K e u.v)
    (hY : (Fintype.card Y : ℝ) ≤ K^D) (hE : (Fintype.card E : ℝ) ≤ K^(2*D))
    {A : Matrix (U × Y) E ℝ} (hA : Admissible A R) :
    Controlled μ (pencil u A (Fintype.card U)) R (gain C D e) (exceptional K e) :=
  pencil_tail hop p.base (by linarith only [p.dim]) p.rad_four p.rate p.rate1 p.pencil_size hu
    (hU.trans p.physical) hE (hY.trans p.physical) hd hs p.trace_budget hA

lemma prepare {a : Signal μ P} {u : Signal μ U} {g : X → Y → ℝ}
    (B : modelData a m (Fintype.card U) ((m:ℝ)^(1.55:ℝ)))
    (hp : Program U Y (a.copies m) (a.copies m).v K e (width D e) m)
    (hu : 0 < Fintype.card U)
    {J} (hl : Lift (extra a (a.copies m)) (a.copies m) u J) (hj : Op J (b^2))
    (hg : Tracks (extra a (a.copies m)) (a.copies m) g (b^2)) :
    let f := action (B.operator u) g
    Compressed μ f (testSize K D e m 1 δ * Fintype.card Y / Fintype.card U) (δ/2) ∧
      ∃ C : Mat (U × Y), Admissible C R ∧ rms μ (fun x => f x - C *ᵥ f x) ≤ δ/2 := by
  obtain ⟨A,hf,ha,ht⟩ := B.realized hl rfl (Nat.cast_pos.mpr hu) p.Mpos hj hg
  have hc := zero_lt_one.trans_le (p.c₁ p.oneB)
  have hp' := p.tol_pos p.oneB
  have hl' := p.tol_le p.oneB
  have ht' := p.internal.tol_bound p.oneB p.b_le
  have h₁ := p.internal.cost_le hp' hl' ht' (le_refl 220)
  have h₂ := p.internal.sqrt_cost_le hp' hl' ht' (le_refl 220)
  have hcomp := hp.compress hc ha ht hp' hl'
  obtain ⟨A',hA',hb⟩ := hp.approx hc ha ht hp' hl'
  rw [p.tol_eq p.oneB] at hcomp hb
  dsimp only
  rw [hf]
  refine ⟨hcomp.mono ?_ le_rfl,A',hA'.mono (h₂.trans p.rad_internal),hb⟩
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

end Budget

end LogRank.TangentQuantum
