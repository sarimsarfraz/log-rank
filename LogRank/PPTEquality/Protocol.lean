module
public import LogRank.PPTEquality.Intersection

/-! Correctness of the intersection test and a binary representation of every message. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.EqComm
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X Y I J K L : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Fintype K] [Fintype L]


variable {n m t : ℕ} {γ : ℝ}

lemma agree_le (hγ : γ < 1/2) (ht : 2 ≤ (t:ℝ)*(1/2-γ)) (hm : 0 < m)
    {v : bits n → square m → symbol t} (hv : Good v univ) {x y : bits n} (he : x ≠ y) :
    (agree (v x) (v y):ℝ) / Fintype.card (square m) ≤ 1/2-γ := by
  have hd : 0 < (Fintype.card (square m):ℝ) := by
    rw [Fintype.card_prod,Fintype.card_fin]
    positivity
  have ht' : 0 < (t:ℝ) := pos_of_mul_pos_left (by linarith only [ht] :
    0 < (t:ℝ)*(1/2-γ)) (sub_nonneg.mpr hγ.le)
  have h : (t:ℝ) * agree (v x) (v y) ≤ 2 * Fintype.card (square m) := by
    exact_mod_cast hv x (mem_univ _) y (mem_univ _) he
  rw [div_le_iff₀ hd]
  apply le_of_mul_le_mul_left _ ht'
  rw [← mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_right ht hd.le)

lemma decides (hγ : γ < 1/2) (ht : 2 ≤ (t:ℝ)*(1/2-γ)) (hm : 0 < m)
    {v : bits n → square m → symbol t} (hv : Good v univ) :
    Decides same (fun x => send (pick hm) (row (v x))) (fun y => send (pick hm) (column (v y)))
      (read (compare hm)) γ := by
  refine ⟨measurement _,fun x y => ?_⟩
  rw [intersection]
  by_cases he : x = y
  · have hd : 0 < (Fintype.card (square m):ℝ) := by
      rw [Fintype.card_prod,Fintype.card_fin]
      positivity
    simp only [same,he,decide_true,ite_true,agree_self,div_self hd.ne']
    linarith only [hγ]
  · simpa only [same,decide_eq_true_eq,ite_eq_right he] using agree_le hγ ht hm hv he

variable [DecidableEq I] [DecidableEq J]

lemma reindex_score (μ ν : Law X) (a b : X → I) (f : I → I → Bool) (e : I ≃ J) :
    score (read (fun i j => f (e.symm i) (e.symm j)))
      (send μ (fun i => e (a i))) (send ν (fun j => e (b j))) =
    score (read f) (send μ a) (send ν b) := by
  simp only [score_send,Equiv.symm_apply_apply]

lemma binary_protocol (hγ : γ < 1/2) (ht : 2 ≤ (t:ℝ)*(1/2-γ)) (hm : 0 < m)
    {v : bits n → square m → symbol t} (hv : Good v univ) :
    let a := (t+1)*m
    ∃ (A B : bits n → Fin m → bits a) (f : bits a → bits a → Bool),
      Decides (fun x y => decide (x = y)) (fun x => send (pick hm) (A x))
        (fun y => send (pick hm) (B y)) (read f) γ := by
  let a := (t+1)*m
  let e : Message m t ≃ bits a := Fintype.equivOfCardEq ((card_message m t).trans (bits_card a).symm)
  refine ⟨fun x i => e (row (v x) i),fun y j => e (column (v y) j),
    fun i j => compare hm (e.symm i) (e.symm j),measurement _,fun x y => ?_⟩
  rw [reindex_score]
  have h := (decides hγ ht hm hv).2 x y
  by_cases he : x = y <;> simpa only [same,decide_eq_true_eq,he] using h

end LogRank.PPT.EqComm
