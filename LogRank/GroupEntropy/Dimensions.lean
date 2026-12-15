module

public import LogRank.GroupEntropy.Products

/-!
# Support growth in a finite fusion system

When each product has total constituent dimension bounded by the product
of dimensions, the weighted support of a convolution is submultiplicative.
-/

@[expose] public section
noncomputable section

namespace LogRank.GroupEntropy

open Entropy Entropy.Law Finset Real
open scoped Classical

variable {A : Type} [Fintype A] [Fusion A]

/-- A submultiplicative bound on the total dimension of distinct constituents. -/
structure Degrees (A : Type) [Fintype A] [Fusion A] where
  dim : A → ℕ
  pos : ∀ a, 1 ≤ dim a
  unit : dim Fusion.unit = 1
  fusion : ∀ a b, (∑ z, if 0 < Fusion.kernel a b z then dim z else 0) ≤ dim a * dim b

namespace Degrees

variable (D : Degrees A)

def size (p : Law A) : ℕ := ∑ x, if 0 < p x then D.dim x else 0

theorem size_mul (p u : Law A) : D.size (p*u) ≤ D.size p * D.size u := by
  let d := fun x y z => if 0 < p x ∧ 0 < u y ∧ 0 < Fusion.kernel x y z then D.dim z else 0
  calc
    _ ≤ ∑ z, ∑ x, ∑ y, d x y z := by
      refine sum_le_sum fun z _ => ?_
      split
      next h =>
        obtain ⟨x,y,hx,hy,hz⟩ := (mul_pos_iff p u z).mp h
        calc
          D.dim z = d x y z := by simp [d,hx,hy,hz]
          _ ≤ ∑ y, d x y z := single_le_sum (f := fun b => d x b z)
            (fun _ _ => Nat.zero_le _) (mem_univ y)
          _ ≤ ∑ x, ∑ y, d x y z := single_le_sum (f := fun a => ∑ b, d a b z)
            (fun _ _ => Nat.zero_le _) (mem_univ x)
      exact Nat.zero_le _
    _ ≤ _ := by
      rw [sum_comm,size,size,sum_mul]
      refine sum_le_sum fun x _ => ?_
      rw [sum_comm,mul_sum]
      refine sum_le_sum fun y _ => ?_
      by_cases hx : 0 < p x
      · by_cases hy : 0 < u y
        · simpa only [d,hx,hy,true_and,ite_true] using D.fusion x y
        simp [d,hy]
      simp [d,hx]

theorem size_pow (p : Law A) (t : ℕ) : D.size (p^t) ≤ D.size p ^ t := by
  induction t with
  | zero =>
    rw [pow_zero,pow_zero,one_eq_atom,size]
    rw [sum_eq_single_of_mem Fusion.unit (mem_univ _) (fun x _ hx => by simp [atom,hx])]
    simp [atom,D.unit]
  | succ t ih =>
    rw [pow_succ,pow_succ]
    exact (D.size_mul _ _).trans (Nat.mul_le_mul_right _ ih)

theorem card_le (S : Finset A) : S.card ≤ ∑ x ∈ S, D.dim x := by
  simpa using sum_le_sum (s := S) (fun x _ => D.pos x)

theorem size_le (p : Law A) (S : Finset A) (hs : ∀ x, 0 < p x → x ∈ S) :
    D.size p ≤ ∑ x ∈ S, D.dim x := by
  rw [size,← sum_filter]
  exact sum_le_sum_of_subset (fun x hx => hs x (mem_filter.mp hx).2)

theorem H_pow_le (p : Law A) (S : Finset A) (hs : ∀ x, 0 < p x → x ∈ S)
    {R : ℝ} (hR : (∑ x ∈ S, D.dim x : ℕ) ≤ R) (t : ℕ) :
    (p^t).H ≤ (t : ℝ) * log R := by
  let T := univ.filter (fun x => 0 < (p^t) x)
  have hT : ∀ x, 0 < (p^t) x → x ∈ T := fun x hx => mem_filter.mpr ⟨mem_univ x,hx⟩
  have hcard : 0 < (T.card : ℝ) := by
    obtain ⟨x,hx⟩ := (p^t).exists_pos
    exact_mod_cast card_pos.mpr ⟨x,hT x hx⟩
  have hle : T.card ≤ (∑ x ∈ S, D.dim x) ^ t := by
    refine (D.card_le T).trans ?_
    dsimp [T]
    rw [sum_filter]
    exact (D.size_pow p t).trans (Nat.pow_le_pow_left (D.size_le p S hs) t)
  refine ((p^t).H_le_log_card T hT).trans ?_
  rw [← log_pow]
  exact log_le_log hcard (le_trans (Nat.cast_le.mpr hle)
    (by rw [Nat.cast_pow]; exact pow_le_pow_left₀ (by positivity) hR t))

end Degrees
end LogRank.GroupEntropy
