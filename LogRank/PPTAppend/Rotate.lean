module
public import LogRank.PPTAppend.Extend
public import LogRank.PPTHilbert.Pairing

/-!
# Entropy of a channel with a specified matrix of outcome overlaps
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Block
open Entropy Matrix Finset Real
open Reflection
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {I K L : Type} [Fintype I] [Fintype K] [Fintype L] [DecidableEq I]
    {Q : Mat I} {G : State K} {W : State L} {D : I → Matrix L K ℂ}

omit [Fintype K] in
lemma unit_total (h : Q*Qᴴ = 1) (A : I → I → Mat K) :
    ∑ a, ∑ i, ∑ j, (Q i a * conj (Q j a)) • A i j = ∑ i, A i i := by
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [← Finset.sum_smul]
  have he (j : I) : ∑ a, Q i a * conj (Q j a) = if i = j then 1 else 0 := by
    simpa only [Matrix.mul_apply,conjTranspose_apply,Complex.star_def,Matrix.one_apply] using
      congrArg (fun T : Mat I => T i j) h
  simp [he,ite_smul]

omit [Fintype K] in
lemma rotated_iso (h : Q*Qᴴ = 1) (D : I → Matrix L K ℂ) :
    ∑ a, (mix Qᴴ D a)ᴴ * mix Qᴴ D a = ∑ i, (D i)ᴴ * D i := by
  simp only [mix,conjTranspose_sum,conjTranspose_smul,conjTranspose_apply,
    star_star,Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
    Finset.smul_sum,smul_smul]
  refine Eq.trans ?_ (unit_total h (fun i j => (D i)ᴴ * D j))
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_comm (star _)]; rfl

omit [Fintype L] in
lemma rotated_push (h : Q*Qᴴ = 1) (A : Mat K) (D : I → Matrix L K ℂ) :
    ∑ a, mix Qᴴ D a * A * (mix Qᴴ D a)ᴴ = ∑ i, D i * A * (D i)ᴴ := by
  simp only [mix,conjTranspose_sum,conjTranspose_smul,conjTranspose_apply,
    star_star,Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,Finset.smul_sum,smul_smul]
  exact unit_total h (fun i j => D j * A * (D i)ᴴ)

omit [DecidableEq I] in
lemma rotated_cost (h : ∀ i j, (D i * G.A * (D j)ᴴ).trace = Q i j)
    (U : Mat I) (a : I) : (mix Uᴴ D a * G.A * (mix Uᴴ D a)ᴴ).trace = (Uᴴ * Q * U) a a := by
  simp only [mix,conjTranspose_sum,conjTranspose_smul,conjTranspose_apply,
    star_star,Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,trace_sum,
    trace_smul,smul_eq_mul,h,Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma entropy_change [DecidableEq K] [DecidableEq L] (A : State I)
    (h : Channel G W D) (ha : ∀ i j, (D i * G.A * (D j)ᴴ).trace = A.A i j) :
    W.H ≤ G.H + A.H := by
  refine entropy_push (D := mix A.basisMᴴ D)
    ((rotated_iso A.right _).trans h.iso) ((rotated_push A.right _ _).trans h.push)
    A.spectrum (fun i => ?_)
  rw [rotated_cost ha,A.basis_diag,diagonal_apply_eq,Complex.ofReal_re]
  rfl

variable {X : Type} [Fintype X] [DecidableEq X] [DecidableEq K]
    {μ : Law X} {p : X → Law K} {F : State (X × K)}

namespace Good
variable (h : Good μ p F)
include h

lemma trace_label (f : X → ℂ) :
    (F.A * label K f).trace = ∑ x, μ x * f x := by
  rw [trace,Fintype.sum_prod_type]
  simp only [diag_apply,label,mul_diagonal,h.block,↓reduceIte,Complex.ofReal_mul,
    ← Finset.sum_mul,← Finset.mul_sum,← Complex.ofReal_sum,Law.total,Complex.ofReal_one,mul_one]

lemma outcome (ρ : X → State I) (i j : I) :
    (slot ρ K i * F.A * (slot ρ K j)ᴴ).trace = (mean μ ρ).A i j := by
  rw [Matrix.mul_assoc,trace_mul_comm]
  rw [Matrix.mul_assoc F.A,slot_gram,h.trace_label]
  simp only [mean,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul]

lemma entropy_upper {ρ : X → State I} (hρ : ∀ x, (ρ x).A.PosDef) :
    (Block.extend F ρ).H ≤ F.H + (mean μ ρ).H :=
  entropy_change (mean μ ρ) (extend_channel h.pd hρ) (h.outcome ρ)

lemma bill_add {ρ : X → State I} (hρ : ∀ x, (ρ x).A.PosDef) :
    bill μ (nextLaw p ρ) (Block.extend F ρ) ≤ bill μ p F + holevo μ ρ := by
  simp only [bill,h.next_entropy hρ,Law.E_add,holevo]
  linarith only [h.entropy_upper hρ]

end Good
end LogRank.PPT.Block

