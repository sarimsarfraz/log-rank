module
public import LogRank.TangentFinish.Right
public import LogRank.TangentFinish.Add

/-! Separating the real components from the complex phases. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker ComplexConjugate
open PowersBlocks PowersBlocks.Second ScaleTransfer.Coord ScaleCuts

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I] {μ : Law X}
    {u : Signal μ I} {m n p A m₀ L Lr : ℕ} {S k q C D Z : ℝ}

/-- The independent vector with labels x on the mark and y on the other slots. -/
def inserted (u : Signal μ I) (m : ℕ) (D S : ℝ) (p : ℕ)
    (G : Measurement Bool I) (z : ℂ) (x y : X) :=
  insertMap 1 (pin u m D S) (extend (Fin m → I) G) score (penalty (log (S^p))) z *ᵥ
    Coord.lift (prodVec (u.v x) ((u.copies m).v y))

def repack (m : ℕ) (w : I × (Fin m → I) → ℂ) :=
  fun a => w ((pack I (Fin m)).symm a)

omit [DecidableEq I] in
lemma norm_repack (w : I × (Fin m → I) → ℂ) : cnorm (repack m w) = cnorm w := by
  rw [cnorm,cnorm]
  exact congrArg sqrt (Fintype.sum_equiv (pack I (Fin m)).symm _ _ (fun _ => rfl))

def phaseWeight (z : ℂ) (c d : ℝ) :=
  Complex.exp (z * c) * Complex.exp (z * d) / (exp c : ℂ)

lemma phase_norm {z : ℂ} (hz : z.re = 1) (c d : ℝ) :
    ‖phaseWeight z c d‖ = exp d := by
  rw [phaseWeight,norm_div,norm_mul,Complex.norm_exp,Complex.norm_exp,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,hz,one_mul,mul_zero,sub_zero]
  exact mul_div_cancel_left₀ _ (exp_pos c).ne'

def wave (u : Signal μ I) (m : ℕ) (S : ℝ) (p : ℕ) (G : Measurement Bool I)
    (z : ℂ) (x y : X) {U : ℝ} (l : Outcome U) (b : Bool) :=
  phaseWeight z (score l) (penalty (log (S^p)) b) •
    Coord.lift (component u m l y (G.F b) *ᵥ u.v x)

lemma split_weight (z : ℂ) (c d : ℝ) {J : Type} (v : J → ℝ) :
    phaseWeight z c d • Coord.lift (exp c • v) =
      Complex.exp (z * c) • Complex.exp (z * d) • Coord.lift v := by
  funext i
  simp only [phaseWeight,Pi.smul_apply,smul_eq_mul,Coord.lift,Complex.ofReal_mul]
  rw [← mul_assoc,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (exp_pos _).ne'),mul_assoc]
end LogRank.TangentArity.Cut
