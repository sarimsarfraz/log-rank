module
public import LogRank.PPTSpec

/-! Transposition of the second space and the reversed array indices. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X Y I J K L : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
  [Fintype K] [Fintype L]

omit [Fintype I] [Fintype J] in
lemma herm_pt {T : Mat (I × J)} (h : T.IsHermitian) : (pt T).IsHermitian := by
  ext p q
  exact h.apply (p.1,q.2) (q.1,p.2)

lemma herm_transpose {T : Mat X} (h : T.IsHermitian) (ht : Contraction T) :
    Contraction Tᵀ := by
  intro v
  have hv (x : X) : (Tᵀ *ᵥ v) x = conj ((T *ᵥ fun y => conj (v y)) x) := by
    simp only [mulVec,dotProduct,transpose_apply,map_sum,map_mul,Complex.conj_conj]
    exact sum_congr rfl fun y _ => by rw [← Complex.star_def,h.apply]
  simpa only [hv,Complex.norm_conj] using ht (fun y => conj (v y))

lemma Test.flip {T : Mat (I × J)} (h : Test T) :
    (pt T)ᵀ.IsHermitian ∧ Contraction (pt T)ᵀ :=
  ⟨(herm_pt h.1).transpose,herm_transpose (herm_pt h.1) h.2.2⟩

lemma reorder (f : I × J → I × J → ℂ) :
    (∑ p, ∑ q, f p q) =
    ∑ p : I × J, ∑ q : I × J, f (q.1,p.2) (p.1,q.2) := by
  let r := fun x : (I × J) × (I × J) => ((x.2.1,x.1.2),(x.1.1,x.2.2))
  let e : (I × J) × (I × J) ≃ (I × J) × (I × J) :=
    ⟨r,r,fun _ => rfl,fun _ => rfl⟩
  let g := fun x : (I × J) × (I × J) => f x.1 x.2
  exact (Fintype.sum_prod_type g).symm.trans
    ((e.sum_comp g).symm.trans (Fintype.sum_prod_type (fun x => g (e x))))

end LogRank.PPT
