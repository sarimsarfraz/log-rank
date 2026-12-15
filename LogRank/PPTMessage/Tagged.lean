module
public import LogRank.PPTMessage.Operations

/-! A test selected by a classical coordinate of the second message. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X Y I J K L : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Fintype K] [Fintype L]


def blocks (T : K → Mat I) : Mat (K × I) :=
  Matrix.of fun a b => if a.1 = b.1 then T a.1 a.2 b.2 else 0

lemma blocks_mv (T : K → Mat I) (v : K × I → ℂ) (k : K) (i : I) :
    (blocks T *ᵥ v) (k,i) = (T k *ᵥ fun j => v (k,j)) i := by
  simp only [blocks,mulVec,dotProduct,Fintype.sum_prod_type,of_apply,ite_mul,
    zero_mul,← Finset.ite_sum_zero,Finset.sum_ite_eq,mem_univ,ite_true]

lemma blocks_contract {T : K → Mat I} (h : ∀ k, Contraction (T k)) :
    Contraction (blocks T) := by
  intro v
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [blocks_mv]
  exact sum_le_sum fun k _ => h k (fun i => v (k,i))

omit [Fintype I] [Fintype K] in
lemma blocks_hermitian {T : K → Mat I} (h : ∀ k, (T k).IsHermitian) :
    (blocks T).IsHermitian := by
  ext ⟨k,i⟩ ⟨l,j⟩
  by_cases hk : k = l
  · subst l
    simpa only [blocks,conjTranspose_apply,of_apply,ite_true] using (h k).apply i j
  · simp [blocks,hk,Ne.symm hk]

def pullTag (I J K : Type) : I × J × K ≃ K × I × J :=
  ⟨fun x => (x.2.2,x.1,x.2.1),fun x => (x.2.1,x.2.2,x.1),fun _ => rfl,fun _ => rfl⟩

def tagged (T : K → Mat (I × J)) : Mat (I × J × K) :=
  (blocks T).submatrix (pullTag I J K) (pullTag I J K)

omit [Fintype I] [Fintype J] [Fintype K] in
lemma pt_tagged (T : K → Mat (I × J)) : pt (tagged T) = tagged (fun k => pt (T k)) := by
  ext ⟨i,j,k⟩ ⟨i',j',k'⟩
  by_cases he : k = k'
  · subst k'
    rfl
  · simp [pt,tagged,blocks,pullTag,he,Ne.symm he]

lemma tagged_test {T : K → Mat (I × J)} (h : ∀ k, Test (T k)) :
    Test (tagged T) := by
  refine ⟨(blocks_hermitian (fun k => (h k).1)).submatrix _,
    (blocks_contract (fun k => (h k).2.1)).submatrix _,?_⟩
  rw [pt_tagged]
  exact (blocks_contract (fun k => (h k).2.2)).submatrix _

end LogRank.PPT
