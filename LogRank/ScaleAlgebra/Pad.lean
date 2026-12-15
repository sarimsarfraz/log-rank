module

public import LogRank.ScaleAlgebra.Wick

/-!
# Homogenizing tensor words with an extra letter
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {W I A : Type} {n a b : ℕ}

/-- Two words with equal letter counts differ only by a permutation of slots. -/
lemma perm_of_count [Fintype A] (x y : A → W)
    (h : ∀ q : W → ℕ, ∑ k, q (x k) = ∑ k, q (y k)) :
    ∃ σ : Equiv.Perm A, x ∘ σ = y := by
  have hc (w : W) : Fintype.card {k // y k = w} = Fintype.card {k // x k = w} := by
    rw [Fintype.card_subtype,Fintype.card_subtype,card_filter,card_filter]
    exact (h (fun z => if z = w then 1 else 0)).symm
  let e (w : W) := Fintype.equivOfCardEq (hc w)
  refine ⟨(Equiv.sigmaFiberEquiv y).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv x)),?_⟩
  funext k
  exact (e (y k) ⟨k,rfl⟩).property

/-- Pad a degree-`d` word to length `n` by the new letter `none`. -/
def pad (x : Graded W n) (k : Fin n) : Option W :=
  if h : k.val < x.1.val then some (x.2 ⟨k.val,h⟩) else none

lemma count_pad (x : Graded W n) (q : Option W → ℕ) :
    ∑ k, q (pad x k) = (∑ k, q (some (x.2 k))) + (n-x.1.val) * q none := by
  let f (k : ℕ) := q (if h : k < x.1.val then some (x.2 ⟨k,h⟩) else none)
  change ∑ k : Fin n, f k.val = _
  rw [Fin.sum_univ_eq_sum_range]
  have hn : x.1.val + (n-x.1.val) = n := by omega
  conv_lhs => rw [← hn,sum_range_add,← Fin.sum_univ_eq_sum_range]
  congr 1
  · exact sum_congr rfl fun k _ => by simp [f,k.isLt]
  · simp [f,not_lt_of_ge]

lemma pad_degree {x y : Graded W n} {σ : Equiv.Perm (Fin n)}
    (h : pad x ∘ σ = pad y) : x.1 = y.1 := by
  let q : Option W → ℕ := fun w => if w.isSome then 1 else 0
  have hh : ∑ k, q (pad x k) = ∑ k, q (pad y k) := by
    rw [← h]
    exact (Equiv.sum_comp σ (fun k => q (pad x k))).symm
  rw [count_pad,count_pad] at hh
  exact Fin.ext (by simpa [q] using hh)

lemma pad_injective : Function.Injective (pad (W := W) (n := n)) := by
  rintro ⟨d,x⟩ ⟨e,y⟩ h
  have he : d = e := pad_degree (σ := Equiv.refl _) h
  subst e
  congr 1
  funext k
  have hk := congrFun h ⟨k.val,by omega⟩
  simpa [pad,k.isLt] using hk

lemma pad_perm_iff (x y : Graded W n) : (∃ σ : Equiv.Perm (Fin n), pad x ∘ σ = pad y) ↔
    ∀ q : W → ℕ, ∑ k, q (x.2 k) = ∑ k, q (y.2 k) ∧ x.1 = y.1 := by
  constructor
  · rintro ⟨σ,hσ⟩ q
    refine ⟨?_,pad_degree hσ⟩
    let r : Option W → ℕ := fun w => Option.elim w 0 q
    have hh : ∑ k, r (pad x k) = ∑ k, r (pad y k) := by
      rw [← hσ]
      exact (Equiv.sum_comp σ (fun k => r (pad x k))).symm
    rw [count_pad,count_pad] at hh
    simpa [r] using hh
  · intro h
    apply perm_of_count
    intro q
    rw [count_pad,count_pad]
    exact congrArg₂ (· + ·) (h (q ∘ some)).1 (by rw [(h (q ∘ some)).2])

lemma pad_symm {u : Graded W n → ℝ}
    (hu : ∀ d : Fin (n+1), ∀ x (σ : Equiv.Perm (Fin d.val)), u ⟨d,x ∘ σ⟩ = u ⟨d,x⟩)
    (x y : Graded W n) (σ : Equiv.Perm (Fin n)) (hs : pad x ∘ σ = pad y) : u x = u y := by
  have had := (pad_perm_iff x y).mp ⟨σ,hs⟩
  rcases x with ⟨d,x⟩
  rcases y with ⟨e,y⟩
  have he : d = e := pad_degree hs
  subst e
  obtain ⟨τ,rfl⟩ := perm_of_count x y (fun q => (had q).1)
  exact (hu d x τ).symm

abbrev appendWord (x : Graded W a) (y : Graded W b) : Graded W (a+b) :=
  ⟨addDegree x.1 y.1,appendEquiv W x.1.val y.1.val (x.2,y.2)⟩

lemma pad_append (x : Graded W a) (y : Graded W b) :
    ∃ σ : Equiv.Perm (Fin (a+b)), pad (appendWord x y) ∘ σ =
      appendEquiv (Option W) a b (pad x,pad y) := by
  apply perm_of_count
  intro q
  rw [count_pad,appendEquiv_apply,Fin.sum_univ_add (f := fun k => q (Fin.append (pad x) (pad y) k))]
  simp only [appendWord,addDegree,appendEquiv_apply,Fin.append_left,Fin.append_right]
  rw [Fin.sum_univ_add]
  rw [count_pad,count_pad]
  simp only [Fin.append_left,Fin.append_right]
  rw [show a+b-(x.1.val+y.1.val) = a-x.1.val+(b-y.1.val) by omega,add_mul]
  omega

end LogRank.ScaleAlgebra
