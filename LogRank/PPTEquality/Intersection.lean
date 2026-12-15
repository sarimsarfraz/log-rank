module
public import LogRank.PPTEquality.Classical
public import LogRank.PPTEquality.Code

/-! A random row and an independent random column sample a uniform coordinate of a square word. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.EqComm
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X Y I J K L : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Fintype K] [Fintype L]


open Sim

abbrev Message (m t : ℕ) := (Fin m → Bool) × (Fin m → symbol t)

lemma card_message (m t : ℕ) : Fintype.card (Message m t) = 2^((t+1)*m) := by
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin,add_mul,one_mul,pow_add,pow_mul]
  simp [symbol,mul_comm]

variable {m t : ℕ}

def tag (i : Fin m) (j : Fin m) := decide (i = j)

lemma tag_injective (m : ℕ) : Function.Injective (tag (m := m)) := by
  intro i j he
  have h := congrFun he j
  simpa [tag] using h

def locate (hm : 0 < m) (a : Fin m → Bool) : Fin m :=
  letI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  Function.invFun tag a

lemma locate_tag (hm : 0 < m) (i : Fin m) : locate hm (tag i) = i := by
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  exact Function.leftInverse_invFun (tag_injective _) i

def row (v : square m → symbol t) (i : Fin m) : Message m t := (tag i,fun j => v (i,j))

def column (w : square m → symbol t) (j : Fin m) : Message m t := (tag j,fun i => w (i,j))

def compare (hm : 0 < m) (a b : Message m t) := decide (a.2 (locate hm b.1) = b.2 (locate hm a.1))

def pick (hm : 0 < m) : Law (Fin m) := flat univ ⟨⟨0,hm⟩,mem_univ _⟩

lemma pick_E (hm : 0 < m) (f : Fin m → ℝ) :
    (pick hm).E f = (1/(Fintype.card (Fin m):ℝ)) * ∑ x, f x := by
  rw [← card_univ]
  exact Sim.flat_E (S := univ) ⟨⟨0,hm⟩,mem_univ _⟩ f

lemma intersection (hm : 0 < m) (v w : square m → symbol t) :
    score (read (compare hm)) (send (pick hm) (row v)) (send (pick hm) (column w)) =
      (agree v w:ℝ) / Fintype.card (square m) := by
  rw [score_send]
  have he : (agree v w:ℝ) = ∑ i : Fin m, ∑ j : Fin m, if v (i,j) = w (i,j) then (1:ℝ) else 0 := by
    rw [agree,← sum_boole,Fintype.sum_prod_type]
  simp only [pick_E,compare,row,column,locate_tag,decide_eq_true_eq,
    ← Finset.mul_sum]
  rw [he,Fintype.card_prod,Nat.cast_mul]
  ring

end LogRank.PPT.EqComm
