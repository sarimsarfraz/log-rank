module
public import LogRank.TangentArity.Close
public import LogRank.TangentArity.Component

/-! Restriction to a set of slots, followed by an injective relabeling. -/

@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker


open Prune ScaleTransfer.Coord

variable {A I J X : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
  [Fintype J] [Fintype X] {μ : Law X} {u : Signal μ I}
  {S : Finset A} {P R δ : ℝ} {F : Matrix (A → I) I ℝ}
  {g : Words I S → J} {y : Words I Sᶜ → ℝ}

def extract (F : Matrix (A → I) I ℝ) (S : Finset A)
    (g : Words I S → J) (y : Words I Sᶜ → ℝ) :=
  push g * (contractY (Words I S) y * cutMatrix F S)

lemma extract_op (h : Op F P) (hg : Function.Injective g) (hy : vnorm y ≤ 1) :
    Op (extract F S g y) P :=
  (Op.push hg).on_left ((contract_op _ hy).on_left (cutMatrix_op h _))

lemma extract_approx (h : Approximable (cutMatrix F S) R δ)
    (hg : Function.Injective g) (hy : vnorm y ≤ 1) :
    ∃ G : Matrix J I ℝ, Op G R ∧
      hs2 (extract F S g y - G) ≤ 12*Fintype.card I*δ^2 := by
  obtain ⟨G,hG,he⟩ := h _ hy
  refine ⟨push g * G,(Op.push hg).on_left hG,?_⟩
  rw [extract,← Matrix.mul_sub,hs2_left (push_gram hg)]
  exact he

lemma extract_pair (F : Matrix (A → I) I ℝ) (S : Finset A)
    (g : Words I S → J) (y : Words I Sᶜ → ℝ) (v : I → ℝ) (z : J → ℝ) :
    (extract F S g y *ᵥ v) ⬝ᵥ z =
      (F *ᵥ v) ⬝ᵥ (fun a => z (g ((cutWords I S a).1)) * y ((cutWords I S a).2)) := by
  rw [extract,cutMatrix,← mulVec_mulVec,← mulVec_mulVec,← mulVec_mulVec,
    dotProduct_comm,mv_dot,push_tr,mv_dot,transpose_contract,mv_dot,
    push_tr,dotProduct_comm]
  rfl

omit [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I] in
lemma lifted_pair {v : J → ℝ} (z : J → ℂ) :
    lift v ⬝ᵥ z = ((v ⬝ᵥ Coord.reVec z:ℝ):ℂ) + Complex.I * ((v ⬝ᵥ Coord.imVec z:ℝ):ℂ) := by
  conv_lhs => rw [← Coord.lift_parts z]
  rw [dotProduct_add,dotProduct_smul,smul_eq_mul,dot_lift,dot_lift]

lemma extract_complex (F : Matrix (A → I) I ℝ) (S : Finset A)
    (g : Words I S → J) (y : Words I Sᶜ → ℝ) (v : I → ℝ) (z : J → ℂ) :
    lift (extract F S g y *ᵥ v) ⬝ᵥ z =
      lift (F *ᵥ v) ⬝ᵥ (fun a => z (g ((cutWords I S a).1)) * (y ((cutWords I S a).2):ℂ)) := by
  rw [lifted_pair z,extract_pair,extract_pair,lifted_pair]
  simp only [dotProduct,Coord.reVec,Coord.imVec,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,zero_add]

end LogRank.TangentArity.Cut
