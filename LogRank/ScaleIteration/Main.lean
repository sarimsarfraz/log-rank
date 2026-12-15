module

public import LogRank.ScaleIteration.Promise
public import LogRank.ScaleIteration.Single

/-!
# The polynomial moment model from a schedule and its two induction rules
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleIteration
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleTransfer ScaleModel ScaleAlgebra
open MvPolynomial Finset Matrix ScaleFock ScaleTerminal
open scoped Classical Matrix Kronecker

open Function

variable {X V W : Type} [Fintype X] [Fintype V] [Fintype W]
  {μ : Law X} {n : ℕ} {δ : ℝ} {v : X → V → ℝ} {P : Unit → V → MvPolynomial W ℝ}

lemma gram_bound (h : (singleton n v).Compare μ P (4*n) δ)
    (hd : ∀ i, (P () i).totalDegree ≤ n) :
    nuclear (second μ v - (embed n (P ()))ᵀ * embed n (P ())) ≤ δ := by
  refine singleton_nuclear h (Equiv.funUnique Unit V) (by norm_num)
    v (P ()) _ ?_ ?_ (embed_gram n (P ()) hd)
  · intro x a
    rw [Fintype.prod_unique]
    rfl
  intro a
  rw [Fintype.prod_unique]
  rfl

lemma square_bound (h : (singleton n v).Compare μ P (4*n) δ)
    (hd : ∀ i, (P () i).totalDegree ≤ n) :
    nuclear (second μ (fun x => prodVec (v x) (v x)) -
      (square (embed n (P ())))ᵀ * square (embed n (P ()))) ≤ δ := by
  refine singleton_nuclear h (finTwoArrowEquiv V) (by simp)
    (fun x => prodVec (v x) (v x)) (fun i => P () i.1 * P () i.2)
    _ ?_ ?_ (square_gram n (P ()) hd)
  · intro x a
    rw [Fin.prod_univ_two]
    rfl
  intro a
  rw [Fin.prod_univ_two]
  rfl

/-- The two trace-norm estimates use the same matrix of coefficients. -/
theorem model {α C : ℝ} (h : Schedule replacementCheck α C)
    (ha : Advance) (ht : Terminal)
    (hs : ∀ {s n m W δ c a b}, SmallEnd s n m W δ c a b → Promise s.T n m W δ c) :
    Model α C := by
  intro X V _ _ n K δ hn hk hd hd' hm hV μ v hv
  obtain ⟨ν,W,_,P,hν,hP,hc⟩ := promise ha ht hs (h hn hk hd hd' hm)
    μ (singleton n v) (singleton_valid hn hV hv)
  change Unit → V → MvPolynomial W ℝ at P
  have hdeg (i : V) : (P () i).totalDegree ≤ n := (hP () i).trans (Nat.sub_le n 3)
  exact ⟨ν,W,inferInstance,embed n (P ()),hν,embed_symmetric n (P ()),
    gram_bound hc hdeg,square_bound hc hdeg⟩

#print axioms gram_bound
#print axioms square_bound
#print axioms model

end LogRank.ScaleIteration
