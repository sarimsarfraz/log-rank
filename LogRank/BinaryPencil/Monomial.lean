module
public import LogRank.BinaryPencil.DegreeSpec

/-! The finite difference hypotheses hold for polynomial expressions in the ordinary coordinates. -/
@[expose] public section
noncomputable section
namespace LogRank.BinaryPencil
open Finset
open scoped Classical Pointwise

variable {I J T : Type} [AddCommGroup T] {d n : ℕ} {f g : (I → F) → T}


namespace Degree

theorem const (t : T) (d : ℕ) : Degree d (fun _ : I → F => t) := by
  induction d generalizing t with
  | zero => exact fun _ => rfl
  | succ d ih => exact fun _ => ih (t-t)

theorem mono (h : Degree n f) (hle : n ≤ d) : Degree d f := by
  induction n generalizing d f with
  | zero =>
    have he : f = fun _ => f 0 := funext h
    rw [he]
    exact const _ _
  | succ n ih =>
    cases d with
    | zero => omega
    | succ d => exact fun u => ih (h u) (by omega)

theorem add (hf : Degree n f) (hg : Degree n g) : Degree n (fun z => f z + g z) := by
  induction n generalizing f g with
  | zero => exact fun z => congrArg₂ (· + ·) (hf z) (hg z)
  | succ n ih =>
    intro d
    convert ih (hf d) (hg d) using 1
    funext z
    simp only [step,add_sub_add_comm]

theorem translate (hf : Degree n f) (w : I → F) : Degree n (fun z => f (z+w)) := by
  induction n generalizing f with
  | zero => exact fun z => (hf _).trans (hf _).symm
  | succ n ih =>
    intro d
    convert ih (hf d) using 1
    funext z
    simp only [step,add_right_comm z d w]

theorem sum (A : J → (I → F) → T) (S : Finset J) (h : ∀ j ∈ S, Degree n (A j)) :
    Degree n (fun z => ∑ j ∈ S, A j z) := by
  induction S using Finset.induction_on with
  | empty => simpa using const (I := I) (0:T) n
  | @insert j S hj ih =>
    simp only [sum_insert hj]
    exact (h j (mem_insert_self _ _)).add (ih (fun t ht => h t (mem_insert_of_mem ht)))

variable [Module F T]

theorem scale (hf : Degree n f) (a : F) : Degree n (fun z => a • f z) := by
  induction n generalizing f with
  | zero => exact fun z => congrArg (a • ·) (hf z)
  | succ n ih =>
    intro d
    convert ih (hf d) using 1
    funext z
    simp only [step,smul_sub]

theorem coordinate (hf : Degree n f) (i : I) : Degree (n+1) (fun z => z i • f z) := by
  induction n generalizing f with
  | zero =>
    intro d z
    simp only [step,hf (z+d),hf z,hf (0+d),Pi.add_apply,Pi.zero_apply,add_smul,zero_smul]
    abel
  | succ n ih =>
    intro d
    convert (ih (hf d)).add ((hf.translate d).scale (d i)) using 1
    funext z
    simp only [step,Pi.add_apply,add_smul,smul_sub]
    abel

theorem product (S : Finset J) (p : J → I) (t : T) :
    Degree S.card (fun z => (∏ j ∈ S, z (p j)) • t) := by
  induction S using Finset.induction_on with
  | empty => simpa using const (I := I) t 0
  | @insert j S hj ih =>
    simp only [card_insert_of_notMem hj,prod_insert hj,mul_smul]
    exact ih.coordinate (p j)

theorem polynomial (S : Finset J) (coef : J → T) (terms : J → Finset I)
    (h : ∀ j ∈ S, (terms j).card ≤ n) :
    Degree n (fun z => ∑ j ∈ S, (∏ i ∈ terms j, z i) • coef j) :=
  sum _ S fun j hj => (product (terms j) id (coef j)).mono (h j hj)

end Degree
end LogRank.BinaryPencil
