module
public import LogRank.TangentArity.Grouping
public import LogRank.TangentChoice.Main

/-! The right-edge estimate needed by the entropy recurrence. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker ComplexConjugate
open PowersBlocks PowersBlocks.Second ScaleTransfer.Coord ScaleCuts

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I] {μ : Law X}
    {u : Signal μ I} {m n p A m₀ L Lr : ℕ} {S k q C D Z : ℝ}

def RightBound : Prop :=
  ∀ {X I : Type} [Fintype X] [Fintype I] [DecidableEq I] {μ : Law X}
    {u : Signal μ I} {m n p A m₀ L Lr : ℕ} {S k q C D Z : ℝ},
    Budget I m n p A m₀ S k q C D Z L Lr →
    NoProduct u q p (m+1) m₀ A → u.ensemble.Isotropic 2 → Scalar μ k 1 u.v →
    ∀ G : Measurement Bool I, (∀ i, Op (G.F i) 1) →
    Usual μ q 11996 (fun x => ∀ l : Outcome (bandWidth D S), l ≠ 0 →
      Ready (component u m l x (G.F false)) S p) →
    ∃ P : Mat (Fin n → I × (Fin m → I)),
      (∀ x, 0 < μ x →
        Pᵀ *ᵥ ((u.prod (u.copies m)).copies n).v x = ((u.prod (u.copies m)).copies n).v x) ∧
      Moment P (u.independent (u.copies m))
        (insertMap 1 (pin u m D S) (extend (Fin m → I) G) score (penalty (log (S^p))))
        (n * toll S Z)

theorem recurrence_step (h : RightBound) (v : Budget I m n p A m₀ S k q C D Z L Lr)
    (hop : Operator C L) (hm : Multi C L) (hreg : Regularization Lr)
    (hu : u.ensemble.Isotropic 2) (hc : Scalar μ k 1 u.v)
    (ha : Scalar μ k 1 (u.copies m).v) (hg : NoProduct u q p (m+1) m₀ A)
    (hh : Scope u D k S) {c : ℝ}
    (hw : 2*toll S Z + 2*(log (2*(meanLimit D S+1))+7) ≤ c) :
    Step (E u) n m c := by
  obtain ⟨G,hG,hd,hr⟩ := prepare v hop hm hreg hu hc ha
  obtain ⟨P,hP,hb⟩ := h v hg hu hc G hG hr
  exact hh.step v.count hu P 1 _ _ hP (by simp) hb hd
    (by linarith only [mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (α := ℝ) n)])
end LogRank.TangentArity.Cut
