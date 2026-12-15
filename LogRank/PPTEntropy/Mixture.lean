module
public import LogRank.PPTEntropy.Factor
public import LogRank.PPTEntropy.Concavity

/-! Entropy of a mixture is bounded by the label entropy plus the mean entropy. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker
open Real

variable {X Y I J K L : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
  [Fintype K] [Fintype L]

variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]

/-- A family of factors, concatenated by columns. -/
def join (M : X → Matrix I J ℂ) : Matrix I (X × J) ℂ :=
  Matrix.of fun i p => M p.1 i p.2

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
lemma join_mul (M : X → Matrix I J ℂ) :
    join M * (join M)ᴴ = ∑ x, M x * (M x)ᴴ := by
  ext i j
  simp only [join,Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply,
    Fintype.sum_prod_type,of_apply]

omit [Fintype J] [DecidableEq I] [DecidableEq J] in
lemma gram_col (M : Matrix I J ℂ) (j : J) :
    ((Mᴴ * M) j j).re = ∑ i, ‖M i j‖^2 := by
  rw [Matrix.mul_apply,Complex.re_sum]
  exact sum_congr rfl fun i _ => by rw [conjTranspose_apply,Complex.star_def,mul_comm,
    Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]

omit [DecidableEq J] in
lemma entropy_join {M : X → Matrix I J ℂ} {G : State I}
    (h : ∑ x, M x * (M x)ᴴ = G.A) :
    G.H ≤ ∑ x, ∑ j, negMulLog (∑ i, ‖M x i j‖^2) := by
  simpa only [gram_col,Fintype.sum_prod_type,join,of_apply] using
    State.factor_entropy ((join_mul M).trans h)

variable (μ : Law X) (ρ : X → State I)

def mixFactor (x : X) := (√(μ x):ℂ) • (ρ x).factor

lemma mixFactor_mul :
    ∑ x, mixFactor μ ρ x * (mixFactor μ ρ x)ᴴ = (mean μ ρ).A := by
  refine sum_congr rfl fun x _ => ?_
  rw [mixFactor,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,← Complex.ofReal_mul,
    mul_self_sqrt (μ.nn x),State.factor_right]
  ext i j
  simp only [Matrix.smul_apply,Complex.real_smul,smul_eq_mul]

lemma mixFactor_col (x : X) (j : I) :
    ∑ i, ‖mixFactor μ ρ x i j‖^2 = μ x * (ρ x).eig j := by
  simp only [mixFactor,Matrix.smul_apply,smul_eq_mul,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),mul_pow,sq_sqrt (μ.nn x),
    ← Finset.mul_sum,State.factor_cols]

theorem entropy_mix : (mean μ ρ).H ≤ μ.H + μ.E (fun x => (ρ x).H) := by
  refine (entropy_join (mixFactor_mul μ ρ)).trans ?_
  rw [law_entropy,Law.E,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  simp only [mixFactor_col,negMulLog_mul,sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,
    State.eig_sum,one_mul,State.entropy,le_refl]

lemma holevo_le_entropy : holevo μ ρ ≤ μ.H := by
  unfold holevo
  linarith [entropy_mix μ ρ]

end LogRank.PPT
