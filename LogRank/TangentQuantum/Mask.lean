module
public import LogRank.TangentQuantum.Bands

/-! Orthogonal masks with separated row and column multipliers. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

variable [DecidableEq V] [DecidableEq S] {t : Signal μ V} {s : Signal μ S}
  {u : Signal μ U} {J : Matrix (U × S) V ℝ} {d M b : ℝ} (B : Bands t s d M)


def Bands.keep (i : V) (j : S) : Prop := ∃ r, i ∈ B.left r ∧ j ∈ B.right r

lemma Bands.keep_at {r : B.I} {i : V} (hi : i ∈ B.left r) (j : S) :
    B.keep i j ↔ j ∈ B.right r := by
  refine ⟨?_, fun hj => ⟨r,hi,hj⟩⟩
  rintro ⟨q,hq,hj⟩
  have he : q = r := by
    by_contra hn
    exact disjoint_left.mp (B.apartL hn) hq hi
  rwa [he] at hj

lemma Bands.rpos {r : B.I} {j : S} (hj : j ∈ B.right r) : 0 < mass s j :=
  (B.pos r).trans_le (B.lower r j hj)

lemma Bands.sum_left (g : V → ℝ) (h : ∀ i, (∀ r, i ∉ B.left r) → g i = 0) :
    ∑ i, g i = ∑ r, ∑ i ∈ B.left r, g i := by
  rw [← sum_biUnion (by exact fun i _ j _ hij => B.apartL hij)]
  symm
  exact sum_subset (subset_univ _) fun i _ hi =>
    h i fun r hr => hi (mem_biUnion.mpr ⟨r,mem_univ _,hr⟩)

lemma Bands.sum_keep (g : V → S → ℝ) :
    ∑ i, ∑ j, (if B.keep i j then g i j else 0) =
      ∑ r, ∑ i ∈ B.left r, ∑ j ∈ B.right r, g i j := by
  rw [B.sum_left]
  · refine sum_congr rfl fun r _ => sum_congr rfl fun i hi => ?_
    simp [B.keep_at hi]
  · intro i hi
    have hz : ∀ j, ¬B.keep i j := fun _ h => by obtain ⟨r,hr,_⟩ := h; exact hi r hr
    simp [hz]

def Bands.mask (A : Matrix V (U × S) ℝ) : Matrix V (U × S) ℝ :=
  Matrix.of fun i j => if B.keep i j.2 then A i j else 0

omit [Fintype U] in
lemma Bands.mask_entry (A : Matrix V (U × S) ℝ) (i : V) (j : U × S) :
    B.mask A i j = if B.keep i j.2 then A i j else 0 := rfl

lemma Bands.masked (A W : Matrix V (U × S) ℝ) (c : V → ℝ) (q : S → ℝ)
    (l : B.I → ℝ) {R : ℝ} (hr : 0 ≤ R) (ha : Op A b)
    (hw : ∀ i a j, W i (a,j) =
      if B.keep i j then c i * q j * A i (a,j) else 0)
    (hl : ∀ r, ∀ i ∈ B.left r, |c i| ≤ l r)
    (hq : ∀ r, ∀ j ∈ B.right r, |l r * q j| ≤ R) :
    Op W (R*b) := by
  refine ⟨mul_nonneg hr ha.nn,fun v => ?_⟩
  rw [vnorm_iff (mul_nonneg (mul_nonneg hr ha.nn) (vnorm_nn v)),mul_pow,
    vnorm_sq,dot_sq,dot_sq,Fintype.sum_prod_type]
  let w := fun r : B.I => fun z : U × S =>
    if z.2 ∈ B.right r then q z.2 * v z else 0
  have h₁ (r : B.I) (i : V) (hi : i ∈ B.left r) :
      (W *ᵥ v) i = c i * (A *ᵥ w r) i := by
    simp only [mulVec,dotProduct,Fintype.sum_prod_type,hw,B.keep_at hi,w,Finset.mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by split <;> ring
  have h₂ (r : B.I) :
      l r ^2 * (w r ⬝ᵥ w r) ≤ R^2 * ∑ j ∈ B.right r, ∑ a, v (a,j)^2 := by
    rw [dot_sq,Fintype.sum_prod_type,sum_comm]
    rw [← sum_subset (f := fun j => ∑ a, w r (a,j) ^ 2)
      (subset_univ (B.right r)) (by intro j _ hj; simp [w,hj])]
    simp only [Finset.mul_sum]
    refine sum_le_sum fun j hj => sum_le_sum fun a _ => ?_
    simp only [w,hj,ite_true,← mul_pow,← mul_assoc]
    rw [mul_pow,mul_pow R]
    exact mul_le_mul_of_nonneg_right ((sq_le_sq.mpr ((hq r j hj).trans
      (le_abs_self _)))) (sq_nonneg _)
  have h₃ (r : B.I) : ∑ i ∈ B.left r, (W *ᵥ v) i ^ 2 ≤
      (R*b)^2 * ∑ j ∈ B.right r, ∑ a, v (a,j)^2 := by
    have hx := ha.quad (w r)
    rw [dot_sq] at hx
    calc
      _ ≤ ∑ i ∈ B.left r, l r^2 * (A *ᵥ w r) i ^2 := sum_le_sum fun i hi => by
        rw [h₁ r i hi,mul_pow]
        exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr
          ((hl r i hi).trans (le_abs_self _))) (sq_nonneg _)
      _ ≤ ∑ i, l r^2 * (A *ᵥ w r) i ^2 := sum_le_sum_of_subset_of_nonneg
        (subset_univ _) fun _ _ _ => by positivity
      _ ≤ l r^2 * (b^2 * (w r ⬝ᵥ w r)) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hx (sq_nonneg _)
      _ ≤ _ := by
        rw [mul_left_comm, mul_pow R b, mul_comm (R^2),mul_assoc]
        exact mul_le_mul_of_nonneg_left (h₂ r) (sq_nonneg _)
  rw [B.sum_left]
  · refine (sum_le_sum fun r _ => h₃ r).trans ?_
    rw [← Finset.mul_sum,sum_comm (f := fun a j => v (a,j)^2)]
    exact mul_le_mul_of_nonneg_left
      (bands_sum B.right B.apartR (fun j => sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _)
  · intro i hi
    have hz : ∀ j, ¬B.keep i j := fun _ h => by obtain ⟨r,hr,_⟩ := h; exact hi r hr
    simp [mulVec,dotProduct,hw,hz]

end LogRank.TangentQuantum
