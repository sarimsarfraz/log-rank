module
public import LogRank.Heat.Basic

/-!
# A finite, log-uniform grid

The sampled times are all distinct. The same grid telescopes both a
single-step drop and the change caused by multiplying time by m.
-/

@[expose] public section
noncomputable section

namespace LogRank.Heat.Grid
open Entropy Entropy.Law Finset Real
open scoped Classical

variable (T : Grid)

theorem law_E (f : T.Index → ℝ) : T.law.E f = (∑ u, f u) / (T.L * (T.A:ℝ)) := by
  rw [law,uniform_E,T.size,Nat.cast_mul]

theorem size_pos : 0 < T.L * (T.A:ℝ) :=
  mul_pos (Nat.cast_pos.mpr T.hL) (Nat.cast_pos.mpr T.hA)

theorem lower (u : T.Index) : 2^u.1.val * T.A ≤ T.time u :=
  Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

theorem upper (u : T.Index) : T.time u < 2^(u.1.val+1) * T.A := by
  rw [time,pow_succ,mul_assoc,two_mul]
  exact Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left u.2.isLt _) (by positivity)

theorem time_ge (u : T.Index) : T.A ≤ T.time u :=
  (Nat.le_mul_of_pos_left T.A (by positivity : 0 < 2^u.1.val)).trans (T.lower u)

theorem time_pos (u : T.Index) : 1 ≤ T.time u := T.hA.trans_le (T.time_ge u)

theorem time_lt (u : T.Index) : T.time u < 2^T.L * T.A :=
  (T.upper u).trans_le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) u.1.isLt))

theorem time_injective : Function.Injective T.time := by
  have hlt (u v : T.Index) (h : u.1.val < v.1.val) : T.time u < T.time v :=
    (T.upper u).trans_le ((Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) h)).trans (T.lower v))
  intro u v he
  have h : u.1.val = v.1.val := le_antisymm
    (le_of_not_gt fun h => (hlt _ _ h).ne he.symm)
    (le_of_not_gt fun h => (hlt _ _ h).ne he)
  refine Prod.ext (Fin.ext h) (Fin.ext ?_)
  rw [time,time,h] at he
  exact Nat.add_left_cancel (Nat.mul_left_cancel (by positivity) he)

theorem drop (d : ℕ → ℝ) (hn : ∀ t, 1 ≤ t → 0 ≤ d t)
    (ha : ∀ t, 1 ≤ t → d (t+1) ≤ d t) :
    T.law.E (fun u => d (T.time u) - d (T.time u+1)) ≤ d 1 / (T.L * (T.A:ℝ)) := by
  rw [law_E]
  apply div_le_div_of_nonneg_right _ T.size_pos.le
  let f (n : ℕ) := d (n+1) - d (n+1+1)
  let e (u : T.Index) := T.time u - 1
  have he (u : T.Index) : e u + 1 = T.time u := Nat.sub_add_cancel (T.time_pos u)
  have hi : Function.Injective e := fun u v h =>
    T.time_injective (by rw [← he u,← he v,h])
  calc
    _ ≤ ∑ n ∈ range (2^T.L * T.A), f n := by
      apply sum_le_sum_of_injOn e (Set.injOn_of_injective hi)
      · intro n hn
        obtain ⟨u,_,rfl⟩ := mem_image.mp hn
        exact mem_range.mpr ((Nat.sub_le _ _).trans_lt (T.time_lt u))
      · intro u _
        unfold f
        rw [he]
      intro n _ _
      exact sub_nonneg.mpr (ha _ (by omega))
    _ = d 1 - d (2^T.L * T.A + 1) := sum_range_sub' (fun n => d (n+1)) _
    _ ≤ d 1 := sub_le_self _ (hn _ (by omega))

private lemma scale_sum (d : ℕ → ℝ) (b : ℝ)
    (hn : ∀ t, 0 ≤ d t) (hb : ∀ t, d t ≤ b) (L r : ℕ) :
    ∑ j ∈ range L, (d j - d (r+j)) ≤ (r:ℝ) * b := by
  have he := (sum_range_add d L r).symm.trans
    ((congrArg (fun k => ∑ j ∈ range k, d j) (Nat.add_comm L r)).trans (sum_range_add d r L))
  have h₁ : 0 ≤ ∑ j ∈ range r, d (L+j) := sum_nonneg fun j _ => hn _
  have h₂ : ∑ j ∈ range r, d j ≤ r * b :=
    (sum_le_sum (fun j _ => hb j)).trans_eq (by simp)
  rw [sum_sub_distrib]
  linarith

/-- Finite geometric telescoping for arbitrary positive m ≤ 2^r. -/
theorem dilate (d : ℕ → ℝ) (hn : ∀ t, 1 ≤ t → 0 ≤ d t)
    (ha : ∀ t u, 1 ≤ t → t ≤ u → d u ≤ d t) {m r : ℕ} (hm : 1 ≤ m) (hr : m ≤ 2^r) :
    T.law.E (fun u => d (T.time u) - d (m*T.time u)) ≤ (r:ℝ) / T.L * d 1 := by
  rw [law_E,div_le_iff₀ T.size_pos,Fintype.sum_prod_type,sum_comm]
  calc
    _ ≤ ∑ _ : Fin T.A, (r:ℝ) * d 1 := by
      refine sum_le_sum fun i _ => ?_
      let t (j : ℕ) := 2^j * (T.A+i.val)
      have ht (j) : 1 ≤ t j := Nat.mul_pos (by positivity) (by have := T.hA; omega)
      have hn' (j) : 0 ≤ d (t j) := hn _ (ht j)
      have hb (j) : d (t j) ≤ d 1 := ha 1 _ le_rfl (ht j)
      refine le_trans ?_ (scale_sum (fun j => d (t j)) _ hn' hb T.L r)
      rw [← Fin.sum_univ_eq_sum_range]
      refine sum_le_sum fun j _ => sub_le_sub_left ?_ _
      change d (t (r+j.val)) ≤ d (m*t j.val)
      apply ha _ _ (Nat.mul_pos hm (ht _))
      rw [show t (r+j.val) = 2^r * t j.val by simp only [t,pow_add,mul_assoc]]
      exact Nat.mul_le_mul_right _ hr
    _ = _ := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      have hL := (Nat.cast_pos (α := ℝ)).mpr T.hL
      field_simp

end LogRank.Heat.Grid
