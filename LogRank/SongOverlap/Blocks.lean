module
public import LogRank.SongOverlap.Polar

/-! Block matrices for the square root sampling law. -/
@[expose] public section
noncomputable section
namespace LogRank.SongZhang.Gram.Ridge
open Entropy PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X ι β : Type} [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι]
  [Fintype β]

def blocks (P : X → Mat ι) : Mat (X × ι) :=
  Matrix.of fun a b => if a.1 = b.1 then P a.1 a.2 b.2 else 0

def tensor (ι : Type) [DecidableEq ι] (R : Mat X) : Mat (X × ι) :=
  Matrix.of fun a b => if a.2 = b.2 then R a.1 b.1 else 0

def tower (A : X → Matrix ι β ℝ) : Matrix (X × ι) β ℝ :=
  Matrix.of fun i j => A i.1 i.2 j

omit [DecidableEq ι] [Fintype X] [Fintype ι] in
lemma blocks_transpose (P : X → Mat ι) : (blocks P)ᵀ = blocks (fun x => (P x)ᵀ) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases h : i = j
  · subst j; simp [blocks]
  · simp [blocks,h,Ne.symm h]

omit [DecidableEq X] [Fintype X] [Fintype ι] in
lemma tensor_transpose (R : Mat X) : (tensor ι R)ᵀ = tensor ι Rᵀ := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp [tensor,eq_comm]

omit [DecidableEq ι] in
lemma blocks_left (P : X → Mat ι) (A : Mat (X × ι)) (i x : X) (a b : ι) :
    (blocks P * A) (i,a) (x,b) = ∑ j, P i a j * A (i,j) (x,b) := by
  simp [Matrix.mul_apply,blocks,Fintype.sum_prod_type,ite_mul]

omit [DecidableEq ι] in
lemma blocks_right (P : X → Mat ι) (A : Mat (X × ι)) (i x : X) (a b : ι) :
    (A * blocks P) (i,a) (x,b) = ∑ j, A (i,a) (x,j) * P x j b := by
  simp [Matrix.mul_apply,blocks,Fintype.sum_prod_type,mul_ite]

omit [DecidableEq X] in
lemma tensor_right (R : Mat X) (A : Mat (X × ι)) (i x : X) (a b : ι) :
    (A * tensor ι R) (i,a) (x,b) = ∑ j, A (i,a) (j,b) * R j x := by
  simp [Matrix.mul_apply,tensor,Fintype.sum_prod_type,mul_ite]

omit [DecidableEq ι] in
lemma blocks_mul (P Q : X → Mat ι) : blocks P * blocks Q = blocks (fun i => P i * Q i) := by
  ext ⟨i,a⟩ ⟨x,b⟩
  rw [blocks_left]
  by_cases h : i = x <;> simp [blocks,h,Matrix.mul_apply]

omit [DecidableEq X] in
lemma tensor_mul (R S : Mat X) : tensor ι R * tensor ι S = tensor ι (R*S) := by
  ext ⟨i,a⟩ ⟨x,b⟩
  rw [tensor_right]
  by_cases h : a = b <;> simp [tensor,h,Matrix.mul_apply]

lemma sandwich_apply (P Q : X → Mat ι) (R : Mat X) (i x : X) (a b : ι) :
    (blocks P * tensor ι R * blocks Q) (i,a) (x,b) = R i x * (P i * Q x) a b := by
  rw [blocks_right]
  conv_rhs => rw [Matrix.mul_apply,mul_sum]
  simp only [blocks_left,tensor,of_apply,mul_ite,mul_zero,sum_ite_eq',
    mem_univ,ite_true]
  exact sum_congr rfl fun _ _ => by ring

omit [Fintype X] [Fintype ι] [DecidableEq ι] in
lemma blocks_sub (P Q : X → Mat ι) :
    blocks P - blocks Q = blocks (fun i => P i - Q i) := by
  ext ⟨i,a⟩ ⟨x,b⟩
  by_cases h : i = x <;> simp [blocks,h]

omit [Fintype X] [Fintype ι] in
lemma blocks_one : blocks (fun _ : X => (1 : Mat ι)) = 1 := by
  ext ⟨i,a⟩ ⟨x,b⟩
  simp [blocks,Matrix.one_apply,ite_and]

lemma blocks_psd {P : X → Mat ι} (h : ∀ i, (P i).PosSemidef) : (blocks P).PosSemidef := by
  have he := gram_psd (blocks (fun i => root (h i)))
  simpa only [blocks_transpose,blocks_mul,root_gram] using he

lemma tensor_psd {R : Mat X} (h : R.PosSemidef) : (tensor ι R).PosSemidef := by
  have he := gram_psd (tensor ι (root h))
  simpa only [tensor_transpose,tensor_mul,root_gram] using he

lemma blocks_dom {P Q : X → Mat ι} (hp : ∀ i, (P i).PosSemidef)
    (hq : ∀ i, (Q i).PosSemidef) (h : ∀ i, Dom (P i) (Q i)) : Dom (blocks P) (blocks Q) := by
  apply Dom.of_psd
  rw [blocks_sub]
  exact blocks_psd fun i => (h i).psd (symm_of_psd (hp i)) (symm_of_psd (hq i))

lemma diag_trace (P : X → Mat ι) (R : Mat X) :
    (blocks P * tensor ι R).trace = ∑ i, R i i * (P i).trace := by
  simp only [trace,diag_apply,Fintype.sum_prod_type,blocks_left,tensor,of_apply,
    mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

lemma couple_trace (p : Law X) (ρ : State X) (h : ∀ x, ρ.A x x = p x) (P Q : X → Mat ι) :
    let S := tensor ι (root ρ.psd)
    (blocks P * S * blocks Q * S).trace =
      p.E (fun x => ((couple p ρ h).post x).E (fun i => (P i * Q x).trace)) := by
  intro S
  refine Eq.trans ?_ (coupled_E p ρ h (fun x i => (P i * Q x).trace)).symm
  simp only [S,trace,diag_apply,Fintype.sum_prod_type,tensor_right,sandwich_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  have he : root ρ.psd x i = root ρ.psd i x := by
    exact congrArg (fun A : Mat X => A i x) (root_symm ρ.psd)
  rw [he]
  exact sum_congr rfl fun _ _ => by ring

omit [DecidableEq X] [DecidableEq ι] in
lemma tower_hs (p : Law X) (A : X → Matrix ι β ℝ) :
    hs2 (tower (fun i => √(p i) • A i)) = p.E (fun i => hs2 (A i)) := by
  simp only [hs2,Fintype.sum_prod_type,tower,of_apply,Matrix.smul_apply,
    smul_eq_mul,mul_pow,sq_sqrt (p.nn _),Law.E,mul_sum]

lemma tower_mul (p : Law X) (A B : X → Matrix ι β ℝ) (P Q : X → Mat ι) (g : Mat X)
    (h : ∀ i x, g i x • (P i * (Q x)ᵀ) = A i * (B x)ᵀ) :
    blocks P * tensor ι (mask (fun i => √(p i)) g) * (blocks Q)ᵀ =
    tower (fun i => √(p i) • A i) * (tower (fun x => √(p x) • B x))ᵀ := by
  rw [blocks_transpose]
  ext ⟨i,a⟩ ⟨x,b⟩
  rw [sandwich_apply,mask_apply]
  have he := congrArg (fun M : Mat ι => M a b) (h i x)
  simp only [Matrix.mul_apply,Matrix.smul_apply,transpose_apply,smul_eq_mul] at he
  simp only [Matrix.mul_apply,tower,of_apply,Matrix.smul_apply,transpose_apply,smul_eq_mul]
  calc
    _ = √(p i) * (g i x * (∑ j, P i a j * Q x b j)) * √(p x) := by ring
    _ = _ := by
      rw [he,mul_sum,sum_mul]
      exact sum_congr rfl fun _ _ => by ring

end LogRank.SongZhang.Gram.Ridge
