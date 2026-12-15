module
public import LogRank.TangentArity.SpectralMean

/-! The two spectral frame changes in the scalar interpolation argument. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity
open Real Finset ScaleTransfer ScaleTransfer.Coord
open Entropy PowersEntropy CubePower Matrix SongZhang SongZhang.Gram
open TangentStates
open scoped Classical Matrix

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I] {μ : Law X}
  (R Z : State I)

lemma frame_norm (v : I → ℂ) : cnorm (opC R.Uᵀ v) = cnorm v := by
  have h₀ : Small R.U := fun x => by rw [← quad_gram,R.U_left,quad_one]
  have h₁ : Small R.Uᵀ := fun x => by rw [← quad_gram,transpose_transpose,R.U_right,quad_one]
  refine le_antisymm (small_c h₁ v) ?_
  have hu := small_c h₀ (opC R.Uᵀ v)
  rwa [← opC_mul,R.U_right,opC_one] at hu

def entry (B : Matrix I I ℂ) (p : I × I) :=
  lift (R.U.col p.1) ⬝ᵥ (B *ᵥ lift (Z.U.col p.2))

lemma entry_left (B : Matrix I I ℂ) (i j : I) :
    entry R Z B (i,j) = opC Z.Uᵀ (Bᵀ *ᵥ lift (R.U.col i)) j := by
  rw [entry,← dotProduct_transpose_mulVec]
  rfl

lemma entry_right (B : Matrix I I ℂ) (i j : I) :
    entry R Z B (i,j) = opC R.Uᵀ (B *ᵥ lift (Z.U.col j)) i := rfl

lemma entry_plain (i j : I) :
    opC Z.Uᵀ (lift (R.U.col i)) j = (overlap R Z i j : ℂ) := by
  change lift (Z.U.col j) ⬝ᵥ lift (R.U.col i) = _
  rw [dotProduct_comm,dot_lift]
  rfl

lemma entry_orth (B : Matrix I I ℂ) (i : I) :
    ∑ j, (overlap R Z i j:ℂ) * entry R Z B (i,j) =
      lift (R.U.col i) ⬝ᵥ B *ᵥ lift (R.U.col i) := by
  simp_rw [← entry_plain,entry_left]
  rw [← dotProduct,opC_dot,transpose_transpose,← opC_mul,Z.U_right,opC_one,
    dotProduct_transpose_mulVec]

lemma entry_average (a : Signal μ I) (Z : State I) (B : ℂ → Matrix I I ℂ) :
    let R := a.ensemble.state
    unshifted (entryMass R Z) (fun p z => entry R Z (B z) p) =
      fun z => meanC μ (fun x => lift (a.v x) ⬝ᵥ (B z *ᵥ lift (a.v x))) := by
  intro R
  funext z
  rw [unshifted,← spectral_quad a (B z),Fintype.sum_prod_type]
  change _ = ∑ i, (R.eigen i : ℂ)*(lift (R.U.col i) ⬝ᵥ (B z *ᵥ lift (R.U.col i)))
  simp only [entryMass,Complex.ofReal_mul,mul_assoc,← Finset.mul_sum,entry_orth]

lemma entry_left_sum (a : Signal μ I) (Z : State I) (B : Matrix I I ℂ) :
    let R := a.ensemble.state
    ∑ p, R.eigen p.1 * ‖entry R Z B p‖^2 =
      μ.E (fun x => cnorm (Bᵀ *ᵥ lift (a.v x))^2) := by
  intro R
  refine Eq.trans ?_ (spectral_norm a Bᵀ)
  rw [Fintype.sum_prod_type]
  simp only [entry_left,← Finset.mul_sum,← cnorm_sq,frame_norm]
  rfl

lemma entry_right_sum (R : State I) (b : Signal μ I) (B : Matrix I I ℂ) :
    let Z := b.ensemble.state
    ∑ p, Z.eigen p.2 * ‖entry R Z B p‖^2 =
      μ.E (fun x => cnorm (B *ᵥ lift (b.v x))^2) := by
  intro Z
  refine Eq.trans ?_ (spectral_norm b B)
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [entry_right,← Finset.mul_sum,← cnorm_sq,frame_norm]
  rfl

lemma entry_zero (a : Signal μ I) (Z : State I) (B : Matrix I I ℂ)
    (h : ∀ x, 0 < μ x → Bᵀ *ᵥ lift (a.v x) = lift (a.v x))
    (i : I) (hi : a.ensemble.state.eigen i ≠ 0) (j : I) :
    entry a.ensemble.state Z B (i,j) = overlap a.ensemble.state Z i j := by
  rw [entry_left,spectral_fixed a Bᵀ h i hi,entry_plain]

end LogRank.TangentArity

