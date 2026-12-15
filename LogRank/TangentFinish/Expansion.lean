module
public import LogRank.TangentFinish.Phase

/-! Expanding the product of both rotations at independent labels. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker ComplexConjugate
open PowersBlocks PowersBlocks.Second ScaleTransfer.Coord ScaleCuts

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I] {μ : Law X}
    {u : Signal μ I} {m n p A m₀ L Lr : ℕ} {S k q C D Z : ℝ}

lemma double_rotation {J T V : Type} [Fintype J] [Fintype T] [Fintype V] [DecidableEq V]
    (F : Measurement J V) (G : Measurement T V)
    (c : J → ℝ) (d : T → ℝ) (z : ℂ) (v : V → ℝ) :
    insertMap 1 F G c d z *ᵥ Coord.lift v =
      ∑ j, ∑ b, Complex.exp (z * c j) • Complex.exp (z * d b) •
        Coord.lift (F.F j *ᵥ (G.F b *ᵥ v)) := by
  rw [insertMap,Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one,Matrix.one_mul,
    ← mulVec_mulVec]
  simp only [rotation,spectralSum,sum_mulVec,smul_mulVec,mulVec_sum,mulVec_smul,smul_sum]
  have lift_map (M : Mat V) (x : V → ℝ) :
      M.map Complex.ofReal *ᵥ Coord.lift x = Coord.lift (M *ᵥ x) := opC_lift M x
  simp only [lift_map]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => smul_comm _ _ _

lemma component_apply (u : Signal μ I) (m : ℕ) (G : Measurement Bool I)
    (x y : X) (l : Outcome (bandWidth D S)) (b : Bool) :
    component u m l y (G.F b) *ᵥ u.v x =
      exp (score l) •
      (push (pack I (Fin m)) *ᵥ
        ((pin u m D S).F l *ᵥ
          ((extend (Fin m → I) G).F b *ᵥ prodVec (u.v x) ((u.copies m).v y)))) := by
  rw [component,← mulVec_mulVec,response_apply,← mulVec_mulVec,Cut.level,smul_mulVec,
    mulVec_smul]
  change _ = _ • (_ *ᵥ (_ *ᵥ ((G.F b ⊗ₖ (1:Mat (Fin m → I))) *ᵥ _)))
  rw [kron_prodVec,one_mulVec]
  rfl

lemma expansion (u : Signal μ I) (m : ℕ) (D S : ℝ) (p : ℕ)
    (G : Measurement Bool I) (z : ℂ) (x y : X) :
    repack m (inserted u m D S p G z x y) =
      ∑ l : Outcome (bandWidth D S), ∑ b, wave u m S p G z x y l b := by
  rw [inserted,double_rotation]
  funext a
  simp only [repack,Finset.sum_apply,wave,component_apply,split_weight,Pi.smul_apply,
    Coord.lift,push_apply]
end LogRank.TangentArity.Cut
