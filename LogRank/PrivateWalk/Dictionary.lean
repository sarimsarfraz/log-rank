module
public import LogRank.PrivateWalk.Main
public import LogRank.Ordered.Applications

/-! Private weighted lists, padded by zero increments. -/
@[expose] public section
noncomputable section
namespace LogRank.PrivateWalk
open Finset Ordered TwoThirds
open scoped Classical

variable {X Y Z I E : Type} {S A U : Finset X} {T B V : Finset Y}
  {a b c d k l m n p q r t D K : ℕ}


variable [AddCommGroup E] (D : I → X → Bool) (L : Y → List (I × E))

def word (j : ℕ) (x : X) (y : Y) : E := value D x ((L y).take j)

lemma word_zero (x : X) (y : Y) : word D L 0 x y = 0 := by simp [word,value]

lemma word_stops (j : ℕ) (x : X) (y : Y) (hj : (L y).length ≤ j) :
    word D L j x y = value D x (L y) := by rw [word,List.take_of_length_le hj]

lemma word_height (h : bounded D L k) (m : ℕ) : VectorHeights (word D L) m k := by
  intro x y
  refine le_trans (card_le_card ?_) (h x y)
  intro a ha
  obtain ⟨j,_,rfl⟩ := mem_image.mp ha
  refine mem_image.mpr ⟨min j (L y).length,
    mem_Icc.mpr ⟨Nat.zero_le _,min_le_right _ _⟩,?_⟩
  rw [← List.take_take,List.take_length]
  rfl

lemma word_diff (j : ℕ) (x : X) (y : Y) (hj : j < (L y).length) :
    word D L (j+1) x y - word D L j x y =
      if D (L y)[j].1 x then (L y)[j].2 else 0 := by
  unfold word value
  rw [List.take_succ_eq_append_getElem hj,List.map_append,List.sum_append]
  simp

variable [Fintype X] [Fintype Y] [Fintype I]

theorem private_steps (m : ℕ) :
    PrivateSteps (word D L) m (1+Nat.clog 2 (Fintype.card I)) := by
  let f (x : X) (z : Fin m × Y) := word D L (z.1.val+1) x z.2 - word D L z.1.val x z.2
  change BobProtocol f _
  cases isEmpty_or_nonempty I with
  | inl h =>
    have he : f = fun _ _ => 0 := by
      funext x z
      have hh : L z.2 = [] := by
        cases L z.2 with
        | nil => rfl
        | cons a _ => exact isEmptyElim a.1
      simp [f,word,value,hh]
    rw [he]
    exact .leaf _ _
  | inr h =>
    let a : I := Classical.choice h
    let pair (z : Fin m × Y) : I × E :=
      if hj : z.1.val < (L z.2).length then (L z.2)[z.1.val] else (a,0)
    have he : f = fun x z => if D (pair z).1 x then (pair z).2 else 0 := by
      funext x z
      by_cases hj : z.1.val < (L z.2).length
      · simp only [f,pair,dite_eq_left hj,word_diff D L _ _ _ hj]
      · have h₁ := le_of_not_gt hj
        simp [f,pair,hj,word_stops D L _ _ _ h₁,word_stops D L _ _ _ (Nat.le_succ_of_le h₁)]
    rw [he]
    exact dictionary_step D (fun z => (pair z).1) (fun b z => if b then (pair z).2 else 0)

variable [Module ℝ E]

theorem dictionary (h : bounded D L k) :
    BobProtocol (fun x y => value D x (L y)) (budget (1+Nat.clog 2 (Fintype.card I)) k) := by
  let stop := univ.sup fun y => (L y).length
  have he : word D L stop = fun x y => value D x (L y) := by
    funext x y
    exact word_stops D L _ _ _ (le_sup (f := fun y => (L y).length) (mem_univ y))
  rw [← he]
  exact explicit (private_steps D L stop) (word_zero D L) (word_height D L h _)

theorem dictionary_sums : DictionarySums := by
  intro X Y I E _ _ _ _ _ D L k h
  exact dictionary D L h

def constant (k : ℕ) : ℕ :=
  let K := max 2 k
  (1024*K^2*(K+2))^K

lemma budget_le (R k : ℕ) :
    budget (1+Nat.clog 2 R) k ≤ constant k * Nat.clog 2 (2+R) ^ max 2 k := by
  let K := max 2 k
  let d := Nat.clog 2 (2+R)
  have hd : 1 ≤ d := Nat.clog_pos (by decide) (by omega)
  have hl : Nat.clog 2 R ≤ d := Nat.clog_mono_right _ (by omega)
  have hk : K ≤ K*d := Nat.le_mul_of_pos_right _ hd
  have he : 2 ≤ K := le_max_left _ _
  have hh : max K (1+Nat.clog 2 R+1) ≤ (K+2)*d := by rw [add_mul]; omega
  unfold budget constant
  dsimp only
  rw [← mul_pow,mul_assoc (1024*_) (_+2)]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hh) _

theorem polynomial_cost (h : bounded D L k) :
    BobProtocol (fun x y => value D x (L y))
      (constant k * Nat.clog 2 (2+Fintype.card I) ^ max 2 k) :=
  (dictionary D L h).mono (budget_le _ _)

end LogRank.PrivateWalk
