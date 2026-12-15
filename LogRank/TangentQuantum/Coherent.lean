module
public import LogRank.TangentQuantum.Rare

/-! Compressing a program register and pulling linear and quadratic tests back to the input. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


def contract (s : S → ℝ) (q : Y × S → ℝ) (y : Y) : ℝ := ∑ k, s k * q (y,k)

lemma contract_append [DecidableEq Y] (s : S → ℝ) (q : Y × S → ℝ) :
    contract s q = (appendVec s)ᵀ *ᵥ q := by
  ext i
  simp [contract, appendVec, mulVec, dotProduct, Fintype.sum_prod_type, ite_mul]

lemma contract_dot (s : S → ℝ) (q : Y × S → ℝ) (a : Y → ℝ) :
    a ⬝ᵥ contract s q = prodVec a s ⬝ᵥ q := by
  simp [dotProduct,contract,prodVec,Fintype.sum_prod_type,Finset.mul_sum,mul_assoc]

lemma contract_norm (s : S → ℝ) (q : Y × S → ℝ) :
    vnorm (contract s q) ≤ vnorm s * vnorm q := by
  have ha : Op (appendVec (ι := Y) s) (vnorm s) := by
    refine ⟨vnorm_nn _, fun v => ?_⟩
    rw [appendVec_mul]
    change vnorm (prodVec v s) ≤ _
    rw [vnorm_prod,mul_comm]
  rw [contract_append]
  exact ha.transpose.apply q

omit [Fintype Z] in
lemma contract_map [DecidableEq S] (s : S → ℝ) (q : Y × S → ℝ) (B : Matrix Z Y ℝ) :
    contract s ((B ⊗ₖ (1 : Mat S)) *ᵥ q) = B *ᵥ contract s q := by
  ext i
  simp [contract, mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.one_apply, Finset.mul_sum, ite_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def endSwap (Y S : Type) : (Y × S) × S ≃ (Y × S) × S where
  toFun i := ((i.1.1,i.2),i.1.2)
  invFun i := ((i.1.1,i.2),i.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

lemma contract_cross (s : S → ℝ) (q r : Y × S → ℝ) :
    contract s q ⬝ᵥ contract s r =
    prodVec q s ⬝ᵥ (push (endSwap Y S) *ᵥ prodVec r s) := by
  simp only [dotProduct, contract, prodVec, Fintype.sum_prod_type, push_apply, endSwap,
    Equiv.coe_fn_symm_mk, Finset.sum_mul, Finset.mul_sum]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def coherent (A : Matrix (Y × S) E ℝ) (s : X → S → ℝ) (f : X → E → ℝ) (x : X) : Y → ℝ :=
  contract (s x) (A *ᵥ f x)

lemma coherent_bdd {s : Signal μ S} {f : X → E → ℝ} (hf : Bdd μ f 1)
    {A : Matrix (Y × S) E ℝ} {L : ℝ} (ha : Op A L) :
    Bdd μ (coherent A s.v f) L := by
  intro x hx
  refine (contract_norm _ _).trans ?_
  rw [signal_norm s hx, one_mul]
  simpa only [mul_one] using ha.eval (hf x hx)

lemma coherent_scalar {s : X → S → ℝ} {f : X → E → ℝ} {K e : ℝ}
    (hs : Scalar μ K e (fun x => prodVec (f x) (s x)))
    {A : Matrix (Y × S) E ℝ} (ha : Op A 1) : Scalar μ K e (coherent A s f) := by
  intro B hb
  let T := A ⊗ₖ (1 : Mat S)
  let Q := (B ⊗ₖ (1 : Mat S)) ⊗ₖ (1 : Mat S)
  let Z := push (endSwap Y S)
  have hT : Op T 1 := by simpa only [one_mul] using ha.kron (Op.one S)
  have hQ : Op Q 1 := by
    simpa only [one_mul] using ((Op.of_small hb).kron (Op.one S)).kron (Op.one S)
  have hZ : Op Z 1 := Op.push (endSwap Y S).injective
  have ht := hs _ ((hT.transpose.on_left (hZ.on_left hQ)).on_right hT).small
  simp only [quad_compress,T,Q,kron_prodVec,one_mulVec] at ht
  simp only [PowersEntropy.quad, ← mulVec_mulVec,kron_prodVec,one_mulVec] at ht
  change Tails μ K e (fun x => contract (s x) (A *ᵥ f x) ⬝ᵥ
    B *ᵥ contract (s x) (A *ᵥ f x))
  simp only [← contract_map,contract_cross]
  exact ht

lemma coherent_first {s : X → S → ℝ} {f : X → E → ℝ} {K e : ℝ}
    (hs : Mixed μ K e f s)
    {A : Matrix (Y × S) E ℝ} (ha : Op A 1) : First μ K e (coherent A s f) := by
  intro y hy
  have hi := (Op.inject y S).mono hy
  have ht := hs _ (ha.transpose.on_left hi).small
  have h (x : X) : f x ⬝ᵥ ((Aᵀ * inject y (1 : Mat S)) *ᵥ s x) =
      coherent A s f x ⬝ᵥ y := by
    rw [← mulVec_mulVec, mv_dot Aᵀ, transpose_transpose, dotProduct_comm _ y,
      coherent, contract_dot, dotProduct_comm]
    have he : inject y (1 : Mat S) *ᵥ s x = prodVec y (s x) := by
      ext i
      simp [inject,prodVec,mulVec,dotProduct,Matrix.one_apply,ite_mul]
    rw [he]
  simp only [h] at ht
  exact ht

end LogRank.TangentQuantum
