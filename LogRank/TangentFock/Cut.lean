module
public import LogRank.TangentFock.Axes

/-! Row projections by total degree and the resulting norm bounds. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentFock
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {W U V I J : Type} [Fintype W] [Fintype U] [Fintype V] [Fintype I] [Fintype J]
  {a b n k : ℕ}

def cut (d : I → ℕ) (j : ℕ) : Mat I :=
  diagonal (fun i => if d i = j then 1 else 0)

def slice (d : I → ℕ) (j : ℕ) (X : Matrix I V ℝ) := cut d j * X

abbrev grade (j : ℕ) (X : Matrix (Mono W n) V ℝ) := slice Mono.deg j X

abbrev part (j : ℕ) (R : Matrix (U × Mono W n) V ℝ) :=
  slice (fun i : U × Mono W n => i.2.deg) j R

lemma cut_small (d : I → ℕ) (j : ℕ) : Small (cut d j) := by
  intro v
  simp only [dotProduct,cut,mulVec_diagonal]
  apply sum_le_sum
  intro i _
  split <;> simp [mul_self_nonneg]

omit [Fintype V] in
lemma slice_entry (d : I → ℕ) (j : ℕ) (X : Matrix I V ℝ) (i : I) (v : V) :
    slice d j X i v = if d i = j then X i v else 0 := by
  simp [slice,cut,ite_mul]

lemma slice_le (d : I → ℕ) (j : ℕ) (X : Matrix I V ℝ) : fnorm (slice d j X) ≤ fnorm X :=
  fnorm_small_left (cut_small _ _) _

omit [Fintype V] in
lemma slice_add (d : I → ℕ) (j : ℕ) (X Y : Matrix I V ℝ) :
    slice d j (X+Y) = slice d j X + slice d j Y := Matrix.mul_add _ _ _

omit [Fintype V] in
lemma slice_smul (d : I → ℕ) (j : ℕ) (a : ℝ) (X : Matrix I V ℝ) :
    slice d j (a • X) = a • slice d j X := Matrix.mul_smul _ _ _

omit [Fintype V] in
lemma slice_all (d : I → ℕ) (hd : ∀ i, d i ≤ n) (X : Matrix I V ℝ) :
    ∑ j : Fin (n+1), slice d j X = X := by
  ext i v
  have h : ∀ j : Fin (n+1), d i = j.val ↔ (⟨d i,Nat.lt_succ_of_le (hd i)⟩ : Fin (n+1)) = j :=
    fun _ => ⟨fun e => Fin.ext e,fun e => congrArg Fin.val e⟩
  simp [Matrix.sum_apply,slice_entry,h]

omit [Fintype V] in
lemma grade_all (X : Matrix (Mono W n) V ℝ) :
    ∑ j : Fin (n+1), grade j X = X :=
  slice_all _ (fun x => x.le) _

omit [Fintype V] in
lemma part_all (R : Matrix (U × Mono W n) V ℝ) :
    ∑ j : Fin (n+1), part j R = R :=
  slice_all _ (fun x => x.2.le) _

lemma fnorm_total (Z : I → Matrix J V ℝ) :
    fnorm (∑ i, Z i) ≤ ∑ i, fnorm (Z i) := by
  suffices ∀ S : Finset I, fnorm (∑ i ∈ S, Z i) ≤ ∑ i ∈ S, fnorm (Z i) from this _
  intro S
  induction S using Finset.induction_on with
  | empty => simp [fnorm,hs2]
  | @insert a S h ih =>
    rw [sum_insert h,sum_insert h]
    exact (fnorm_add _ _).trans (add_le_add_right ih _)

lemma grade_total (X : Matrix (Mono W n) V ℝ) :
    fnorm X ≤ ∑ j : Fin (n+1), fnorm (grade j X) := by
  simpa only [grade_all] using fnorm_total (fun j : Fin (n+1) => grade j X)

omit [Fintype V] in
lemma top_short (R : Matrix (U × Mono W n) V ℝ) (h : part n R = 0) : Short R := by
  intro u x v hx
  have he : x.deg = n := le_antisymm x.le (not_lt.mp hx)
  have ht := congrArg (fun Z => Z (u,x) v) h
  simpa [part,slice_entry,he] using ht

end LogRank.TangentFock
