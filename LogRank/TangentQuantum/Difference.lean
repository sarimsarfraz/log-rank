module
public import LogRank.TangentQuantum.Pairing
public import LogRank.ScaleModel.Linear

/-! A named difference and the adjoint of its bilinear evaluation. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


variable {p : Signal μ P} {a : X → V → ℝ} {b L : ℝ}

lemma difference_name (h0 : Named μ p.v (fun _ (_ : Unit) => 1) b)
    (ha : Named μ p.v a b) (hu : Bdd μ a 1) :
    ∃ A : X → Matrix V P ℝ, (∀ y, 0 < μ y → Op (A y) (2*b)) ∧
      ∀ y x, 0 < μ x → A y *ᵥ p.v x = a y - a x := by
  obtain ⟨J,hJ,eJ⟩ := h0
  obtain ⟨F,hF,eF⟩ := ha
  let c : Unit → ℝ := fun _ => 1
  have hc : vnorm c ≤ 1 := by simp [vnorm,dotProduct,c]
  refine ⟨fun y => (vecMulVec (a y) c)*J-F,?_,?_⟩
  · intro y hy
    rw [two_mul]
    exact ((show Op _ 1 from by simpa only [one_mul] using Op.outer (hu y hy) hc).on_left hJ).sub hF
  · intro y x hx
    rw [sub_mulVec,← mulVec_mulVec,← eJ x hx,← eF x hx,outer_apply]
    simp [c,dotProduct]

def differenceTest (D : Matrix Y (V × Z) ℝ) (A : Matrix V P ℝ) : Matrix Y (Z × P) ℝ :=
  D * ((A ⊗ₖ (1 : Mat Z)) * push (Equiv.prodComm Z P))

lemma differenceTest_op {D : Matrix Y (V × Z) ℝ} {A : Matrix V P ℝ}
    (hd : Op D L) (ha : Op A b) : Op (differenceTest D A) (L*b) := by
  have hh := ha.kron (Op.one Z)
  rw [mul_one] at hh
  exact hd.comp (hh.on_right (Op.push (Equiv.prodComm Z P).injective))

omit [Fintype Y] in
lemma differenceTest_apply (D : Matrix Y (V × Z) ℝ) (A : Matrix V P ℝ)
    (c : Z → ℝ) (w : P → ℝ) :
    differenceTest D A *ᵥ prodVec c w = D *ᵥ prodVec (A *ᵥ w) c := by
  have he : push (Equiv.prodComm Z P) *ᵥ prodVec c w = prodVec w c := by
    ext i
    rw [push_apply]
    exact mul_comm _ _
  rw [differenceTest,← mulVec_mulVec,← mulVec_mulVec,he,kron_prodVec,one_mulVec]

lemma differenceTest_pair (D : Matrix Y (V × Z) ℝ) (A : Matrix V P ℝ)
    (c : Z → ℝ) (w : P → ℝ) (h : Y → ℝ) :
    prodVec c w ⬝ᵥ ((differenceTest D A)ᵀ *ᵥ h) = (D *ᵥ prodVec (A *ᵥ w) c) ⬝ᵥ h := by
  rw [mv_dot,transpose_transpose,differenceTest_apply]

lemma differenceTest_perp (D : Matrix Y (V × Z) ℝ) {A : Matrix V P ℝ}
    {w : P → ℝ} (hw : A *ᵥ w = 0) (h : Y → ℝ) (z : Z) :
    (fun i => ((differenceTest D A)ᵀ *ᵥ h) (z,i)) ⬝ᵥ w = 0 := by
  have he := differenceTest_pair D A (Pi.single z 1) w h
  rw [hw, show prodVec (0 : V → ℝ) (Pi.single z 1) = 0 by ext; simp [prodVec],
    mulVec_zero,zero_dotProduct] at he
  symm
  rw [← he,dotProduct_comm (fun i => ((differenceTest D A)ᵀ *ᵥ h) (z,i))]
  simp [dotProduct,prodVec,Fintype.sum_prod_type,Pi.single_apply]

omit [Fintype X] in
lemma adjoint_eq (D : Matrix Y (V × Z) ℝ) (a : X → V → ℝ) (h : X → Y → ℝ)
    (y : X) (c : Z → ℝ) :
    c ⬝ᵥ adjointField D a h y = (D *ᵥ prodVec (a y) c) ⬝ᵥ h y := by
  simp only [adjointField,dotProduct,mulVec,prodVec,Fintype.sum_prod_type,
    Finset.sum_mul,Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext
    rw [sum_comm]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [Fintype X] in
lemma differencePair (D : Matrix Y (V × Z) ℝ) (a : X → V → ℝ) (h : X → Y → ℝ)
    (x y : X) (c : Z → ℝ) {A : Matrix V P ℝ} {w : P → ℝ} (ha : A *ᵥ w = a y - a x) :
    prodVec c w ⬝ᵥ ((differenceTest D A)ᵀ *ᵥ h y) =
      c ⬝ᵥ adjointField D a h y - (D *ᵥ prodVec (a x) c) ⬝ᵥ h y := by
  rw [differenceTest_pair,ha,adjoint_eq]
  have he : prodVec (a y - a x) c = prodVec (a y) c - prodVec (a x) c := by
    ext i
    simp only [prodVec,Pi.sub_apply,sub_mul]
  rw [he,mulVec_sub,sub_dotProduct]

end LogRank.TangentQuantum
