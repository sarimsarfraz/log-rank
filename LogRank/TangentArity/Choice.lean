module
public import LogRank.TangentArity.Budget

/-! The list of real inequalities used at all scales of the recurrence. -/

@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open PowersBlocks PowersBlocks.Second

open ScaleCuts

def toll (S Z : ℝ) := log (10^10 * √S * Z^3)

structure Size (I : Type) [Fintype I] (r k S : ℝ) : Prop where
  dimension : 1 ≤ r
  large : 2 ≤ k
  scale : 2 ≤ S
  logdim : log (Fintype.card I : ℝ) ≤ S
  bound : (Fintype.card I : ℝ) ≤ k^r
  control : 2 * TangentStates.exponent r * log S ≤ log k

def Choice (C : ℝ) (L Lr B A H : ℕ) : Prop :=
  ∀ (I : Type) [Fintype I] {K D e : ℝ} {n : ℕ},
    2 ≤ K → 1 ≤ D → 0 < e → e ≤ 1/10 →
    (2+D/e+log (2+log K))^H ≤ log (n:ℝ) → (2+D/e+log (n:ℝ))^H ≤ log K →
    K^(e/2000) ≤ (Fintype.card I:ℝ) → (Fintype.card I:ℝ) ≤ K^D →
    let r := D/e
    let k := K^e
    let q := K^(e/10^5)
    1 < n ∧ 1000 ≤ log (n:ℝ) ∧ ∃ (N J : ℕ),
      32*(20*TangentStates.exponent r) ≤ slope N ∧
      Size I r k (((100*n)^(jump J ^ N) : ℕ) : ℝ) ∧
      ∀ t : ℕ, t < N → ∀ j : ℕ, J ≤ j → j < jump J →
        let i := jump J ^ t
        let S := (((100*n)^i : ℕ) : ℝ)
        let u := (100*n)^(j*i)
        ∀ m : ℕ, 0 < m → m < (100*n)^i →
          Size I r k S ∧ m+1 ≤ ⌈(n:ℝ)^((2+r)^B)⌉₊ ∧
          ∃ (p : ℕ) (Z : ℝ), (p:ℝ) ≤ (2+r)^B ∧
            Budget I m u p A n S k q C r Z L Lr ∧
            2*toll S Z + 2*(log (2*(meanLimit r S+1))+7) ≤ charge (100*n) i t

def Choices : Prop :=
  ∀ (C : ℝ) (L Lr : ℕ), 1 ≤ C →
    ∃ B H A : ℕ, 1 ≤ B ∧ 1 ≤ H ∧ 1 ≤ A ∧ Choice C L Lr B A H

end LogRank.TangentArity.Cut
