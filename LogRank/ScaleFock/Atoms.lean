module

public import LogRank.ScaleFock.Match

/-!
# A graded vector for each monomial
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleFock
open MvPolynomial Finset Matrix ScaleAlgebra CubeJets
open scoped Classical Matrix Kronecker

variable {W : Type} {a b n : ℕ}

def letters (x : Fin a → W) (i : Fin a) (w : W) : ℝ := if x i = w then 1 else 0

lemma letters_append (x : Fin a → W) (y : Fin b → W) :
    letters (Fin.append x y) = Fin.append (letters x) (letters y) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    funext w
    simp [letters]
  rw [Fin.append_right]
  funext w
  simp [letters]

variable [Fintype W]

lemma letters_dot (x y : Fin a → W) (i j : Fin a) :
    letters x i ⬝ᵥ letters y j = if x i = y j then 1 else 0 := by
  simp [dotProduct,letters,eq_comm]

lemma word_dot (x y : Fin a → W) :
    pureSym (letters x) ⬝ᵥ pureSym (letters y) =
      if counts x = counts y then (factorial (counts x) : ℝ) else 0 := by
  rw [wick]
  simp only [letters_dot]
  exact match_sum x y

lemma grade_here (d : Fin (n+1)) (v : (Fin d.val → W) → ℝ) (x : Fin d.val → W) :
    (grade W d *ᵥ v) ⟨d,x⟩ = v x := by
  simp [grade,push,mulVec,dotProduct]

lemma grade_there {d e : Fin (n+1)} (h : d ≠ e) (v : (Fin d.val → W) → ℝ)
    (x : Fin e.val → W) : (grade W d *ᵥ v) ⟨e,x⟩ = 0 := by
  simp [grade,push,mulVec,dotProduct,h]

def wordVec (d : Fin (n+1)) (x : Fin d.val → W) :=
  grade W d *ᵥ pureSym (letters x)

lemma word_invariant (d e : Fin (n+1)) (x : Fin d.val → W) (z : Fin e.val → W)
    (σ : Equiv.Perm (Fin e.val)) : wordVec d x ⟨e,z ∘ σ⟩ = wordVec d x ⟨e,z⟩ := by
  unfold wordVec
  by_cases hd : d = e
  · subst e
    rw [grade_here,grade_here,pureSym_invariant]
  rw [grade_there hd,grade_there hd]

lemma word_gram (d e : Fin (n+1)) (x : Fin d.val → W) (y : Fin e.val → W) :
    wordVec d x ⬝ᵥ wordVec e y =
      if counts x = counts y then (factorial (counts x) : ℝ) else 0 := by
  unfold wordVec
  by_cases hd : d = e
  · subst e
    rw [grade, push_mulVec_dot (by intro i j h; simpa using h),word_dot]
  have he : counts x ≠ counts y := fun h => hd (Fin.ext (length_eq_of_counts h))
  rw [ite_eq_right he, SongZhang.Gram.mv_dot]
  simp [dotProduct,grade_tr,grade_there hd]

lemma word_mul (d : Fin (a+1)) (e : Fin (b+1)) (x : Fin d.val → W) (y : Fin e.val → W) :
    ScaleAlgebra.mul W a b *ᵥ prodVec (wordVec d x) (wordVec e y) =
      wordVec (addDegree d e) (Fin.append x y) := by
  rw [wordVec,wordVec,mul_pureSym,wordVec,letters_append]

end LogRank.ScaleFock
