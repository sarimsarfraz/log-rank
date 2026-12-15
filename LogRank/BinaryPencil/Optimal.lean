module
public import LogRank.BinaryPencil.OptimalSpec
public import LogRank.BinaryPencil.Inner
public import LogRank.BinaryPencil.Monomial
public import LogRank.BinaryPencil.Degree

/-! Lower bounds of orders k s and k² for full quadratic recovery, without private offsets. -/
@[expose] public section
noncomputable section
namespace LogRank.BinaryPencil
open Finset
open scoped Classical Pointwise


open Matrix

variable {I J K : Type} {n : ℕ}

lemma Degree.entries {A : (I → F) → Matrix J K F}
    (h : ∀ j k, Degree n (fun z => A z j k)) : Degree n A := by
  induction n generalizing A with
  | zero =>
    intro z
    ext j k
    exact h j k z
  | succ n ih =>
    intro d
    exact ih fun j k => h j k d

section RankOne
variable [Fintype I] [Fintype J]

/-- Select one coordinate from each block. -/
def tensor (z : I × J → F) : Matrix (I → J) Unit F :=
  Matrix.of fun w _ => ∏ i, z (i,w i)

omit [Fintype J] in
lemma tensor_degree :
    Degree (Fintype.card I) (tensor (I := I) (J := J)) := by
  apply Degree.entries
  intro w t
  change Degree (Fintype.card I) (fun z : I × J → F => ∏ i, z (i,w i))
  simpa only [card_univ,smul_eq_mul,mul_one] using
    Degree.product (univ : Finset I) (fun i => (i,w i)) (1 : F)

def selector (w : I → J) (ij : I × J) : F := if ij.2 = w ij.1 then 1 else 0

omit [Fintype J] in
lemma select_one (w : I → J) :
    tensor (selector w) *ᵥ (fun _ => 1) = Pi.single w 1 := by
  funext z
  simp only [mulVec,dotProduct,tensor,of_apply,Fintype.sum_unique,mul_one,selector,
    Pi.single_apply,prod_boole,mem_univ,forall_true_left]
  simp only [funext_iff]

lemma tensor_lower [DecidableEq I] (h : BobProtocol (phaseTable (tensor (I := I) (J := J))) n) :
    Fintype.card (I → J) ≤ n := by
  apply inner_lower
  let p := h.precomp id (fun _ : (I → J) → F => (fun _ => 1))
  have he (x : (I → J) → F) :
      (fun w => phaseTable tensor x (fun _ => 1) (selector w)) = x := by
    funext w
    rw [phaseTable,select_one,dotProduct_single,mul_one]
  simpa only [id_eq,he] using
    p.map (fun e y => (fun w => e (selector w)) ⬝ᵥ y)

theorem power_lower : PowerLower := by
  intro d m
  refine ⟨tensor,?_,?_,?_⟩
  · simpa only [Fintype.card_fin] using (tensor_degree (I := Fin d) (J := Fin m))
  · intro z
    simpa using (tensor z).rank_le_card_width
  intro n h
  have ht := tensor_lower (I := Fin d) (J := Fin m) (n := n) h
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at ht
  exact ht

end RankOne

section RankS
variable [Fintype I] [Fintype J]

def lift (J : Type) (z : I → F) : Matrix (I × J) J F :=
  Matrix.of fun i j => if i.2 = j then z i.1 else 0

def grid (J : Type) [Fintype J] (z : I → F) := lift J z * (lift J z)ᵀ

omit [Fintype I] in
lemma grid_entry (z : I → F) (i j : I × J) :
    grid J z i j = if i.2 = j.2 then z i.1 * z j.1 else 0 := by
  simp only [grid,Matrix.mul_apply,transpose_apply,lift,of_apply,ite_mul,zero_mul,
    Fintype.sum_ite_eq]
  by_cases h : i.2 = j.2 <;> simp [h,eq_comm]

omit [Fintype I] in
theorem grid_quadratic : Quadratic (grid (I := I) J) := by
  intro d z w
  ext i j
  simp only [diff,Matrix.sub_apply,Matrix.add_apply,grid_entry,Pi.add_apply,Pi.zero_apply]
  split <;> ring

lemma grid_sum : (∑ i : I, grid J (unit i)) = 1 := by
  ext i j
  rw [Matrix.sum_apply,Matrix.one_apply]
  simp only [grid_entry,unit,Pi.single_apply]
  by_cases h : i.2 = j.2
  · have he : i = j ↔ i.1 = j.1 := ⟨congrArg Prod.fst,fun he => Prod.ext he h⟩
    simp [h,he,eq_comm]
  have he : i ≠ j := fun he => h (congrArg Prod.snd he)
  simp [h,he]

theorem grid_lower (h : BobProtocol (phaseTable (grid (I := I) J)) n) :
    Fintype.card I * Fintype.card J ≤ n := by
  rw [← Fintype.card_prod]
  apply inner_lower
  have he (x y : I × J → F) : (∑ i, phaseTable (grid J) x y (unit i)) = x ⬝ᵥ y := by
    simp only [phaseTable,← dotProduct_sum,← Matrix.sum_mulVec,grid_sum,one_mulVec]
  simpa only [he] using h.map (fun p _ => ∑ i, p (unit i))

theorem quadratic_lower : QuadraticLower := by
  intro k s
  refine ⟨grid (Fin s),grid_quadratic,?_,?_⟩
  · intro z
    exact (rank_mul_le_left _ _).trans ((lift (Fin s) z).rank_le_card_width.trans_eq
      (Fintype.card_fin _))
  intro n h
  simpa only [Fintype.card_fin] using grid_lower h

end RankS
end LogRank.BinaryPencil
