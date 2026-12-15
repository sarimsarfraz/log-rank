module
public import LogRank.ScaleTerminal.Slots

/-! Spectral truncation of one component of a word, with coefficients linear
in the fixed vector. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleTerminal
open ScaleModel Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleFock
open scoped Classical Matrix Kronecker


namespace Entry
variable {X W : Type} [Fintype X] {B : Pool X} {F : Collection X}
  (E : Entry B F.Z) (μ : Law X) (b : Pass)

def prune (i : F.L) (v : E.H → ℝ) (t : E.Choice b) :
    Piece (smaller F B μ b) (F.U i) :=
  if E.Keep b i t then (E.block F μ b t).post (lastMap (E.output i) v)
  else Piece.fixed _ 0

def expansion (i : F.L) (v : E.H → ℝ) : Expansion (smaller F B μ b) (F.U i) :=
  ⟨E.Choice b,inferInstance,E.prune μ b i v⟩

lemma size_prune (i : F.L) (hi : b.mid < F.level i) (v : E.H → ℝ) (t : E.Choice b) :
    (E.prune μ b i v t).size + 4 ≤ F.level i := by
  have hn := Numeric.mid_min b
  rw [prune]
  split
  · rw [Piece.size_post,size_block]
    exact Bin.retained _ hn hi ‹_›
  · rw [Piece.size_fixed]
    omega

variable {μ b E}

lemma valid (hb : B.Valid μ b) (he : E.Valid b) {i : F.L} (hi : b.mid < F.level i)
    {v : E.H → ℝ} (hv : vnorm v ≤ 1) :
    (E.expansion μ b i v).Valid (F.weight i) b.count b.raw := by
  refine ⟨Numeric.choices b he.slots,?_,?_⟩
  · intro t
    change (E.prune μ b i v t).size ≤ F.weight i
    have h := E.size_prune μ b i hi v t
    unfold Collection.weight
    omega
  · intro t
    let R := fun p : Piece (smaller F B μ b) (F.U i) => Op p.A b.raw
    change R (E.prune μ b i v t)
    change E.Choice b at t
    unfold prune
    split
    · unfold R
      exact Piece.op_post (op_block F hb E t) (lastMap_op (output_op he i) hv)
    · unfold R
      exact (Piece.op_fixed (by simp)).mono (Numeric.raw b)

lemma degree {P : (smaller F B μ b).Form W}
    (hd : ∀ i z, (P i z).totalDegree ≤ (smaller F B μ b).weight i)
    (E : Entry B F.Z) {i : F.L} (hi : b.mid < F.level i)
    (v : E.H → ℝ) (z : F.U i) :
    ((E.expansion μ b i v).poly P z).totalDegree+1 ≤ F.weight i := by
  have hn := Numeric.mid_min b
  have hs (t : (E.expansion μ b i v).T) :
      ((E.expansion μ b i v).term t).size ≤ F.level i-4 :=
    Nat.le_sub_of_add_le (E.size_prune μ b i hi v t)
  have hp := Expansion.degree _ hs hd z
  unfold Collection.weight
  omega

variable (E μ b)

def prediction (P : (smaller F B μ b).Form W) (i : F.L) :
    (E.H → ℝ) →ₗ[ℝ] (F.U i → MvPolynomial W ℝ) where
  toFun v := (E.expansion μ b i v).poly P
  map_add' v w := by
    change ∑ t, (E.prune μ b i (v+w) t).poly P =
      (∑ t, (E.prune μ b i v t).poly P) + ∑ t, (E.prune μ b i w t).poly P
    rw [← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    by_cases he : E.Keep b i t
    · simp only [prune,ite_eq_left he,Piece.poly_post,lastMap_add,polyMap_add]
    · simp only [prune,ite_eq_right he,Piece.poly_zero,zero_add]
  map_smul' r v := by
    change ∑ t, (E.prune μ b i (r • v) t).poly P = r • ∑ t, (E.prune μ b i v t).poly P
    rw [Finset.smul_sum]
    refine sum_congr rfl fun t _ => ?_
    by_cases he : E.Keep b i t
    · simp only [prune,ite_eq_left he,Piece.poly_post,lastMap_smul,polyMap_smul]
    · simp only [prune,ite_eq_right he,Piece.poly_zero,smul_zero]

end Entry
end LogRank.ScaleTerminal
