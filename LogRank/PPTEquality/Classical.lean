module
public import LogRank.PPTEquality.Gap

/-! Local basis measurements and a Boolean predicate implement classical simultaneous messages. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.EqComm
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X Y I J K L : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Fintype K] [Fintype L]


open Sim

variable [DecidableEq I] [DecidableEq J]

def point (i : I) : State I where
  A := diagonal (fun k => if i = k then 1 else 0)
  psd := posSemidef_diagonal_iff.mpr (fun _ => by split <;> simp)
  tr := by simp [trace_diagonal]

def read (f : I → J → Bool) : Mat (I × J) :=
  diagonal fun ij => if f ij.1 ij.2 then 1 else 0

omit [Fintype I] [Fintype J] in
lemma pt_read (f : I → J → Bool) : pt (read f) = read f := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [pt,read,of_apply,diagonal_apply,Prod.mk.injEq]
  by_cases h : j = l <;> simp [h,Ne.symm]

omit [Fintype I] [Fintype J] in
lemma measurement (f : I → J → Bool) : Measurement (read f) := by
  rw [Measurement,pt_complement,pt_read]
  have h : (read f).PosSemidef := posSemidef_diagonal_iff.mpr (fun _ => by split <;> simp)
  have hc : (1-read f).PosSemidef := by
    rw [← diagonal_one,read,diagonal_sub]
    exact posSemidef_diagonal_iff.mpr (fun _ => by split <;> simp)
  exact ⟨h,hc,h,hc⟩

lemma score_point (f : I → J → Bool) (i : I) (j : J) :
    score (read f) (point i) (point j) = if f i j then 1 else 0 := by
  simp only [score,read,point,diagonal_kronecker_diagonal,diagonal_mul_diagonal,
    trace_diagonal,Fintype.sum_prod_type,mul_ite,mul_one,mul_zero,
    sum_ite_eq,mem_univ,ite_true]
  split <;> simp

def send (μ : Law X) (a : X → I) := mean μ fun x => point (a x)

lemma score_send (μ : Law X) (ν : Law Y) (a : X → I) (b : Y → J) (f : I → J → Bool) :
    score (read f) (send μ a) (send ν b) =
      μ.E (fun x => ν.E (fun y => if f (a x) (b y) then 1 else 0)) := by
  rw [send,score_mean]
  apply μ.E_congr
  intro x _
  rw [← exchange_score,send,score_mean]
  simp only [exchange_score,score_point]

end LogRank.PPT.EqComm
