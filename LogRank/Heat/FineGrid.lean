module
public import LogRank.Heat.Scales

/-!
# Fine-scale telescoping

Moving r = ⌈2A/n⌉ entries to the right in a single dyadic row
increases n times the starting time by at least one starting time.
We can extend each row past its endpoint. Its first r omitted terms
are at least those at the start of the next row, so cancellation
costs only r terms across all rows.
-/

@[expose] public section
noncomputable section
namespace LogRank.Heat
open Entropy Entropy.Law Finset Real
open scoped Classical

namespace Grid
variable (T : Grid)

private lemma range_shift (f : ℕ → ℝ) (A r : ℕ) :
    ∑ i ∈ range A, (f i - f (r+i)) = ∑ i ∈ range r, (f i - f (A+i)) := by
  have he := (sum_range_add f A r).symm.trans
    ((congrArg (fun k => ∑ i ∈ range k, f i) (Nat.add_comm A r)).trans (sum_range_add f r A))
  rw [sum_sub_distrib,sum_sub_distrib]
  linarith

theorem fine (d : ℕ → ℝ) (hn : ∀ t, 1 ≤ t → 0 ≤ d t)
    (ha : ∀ t u, 1 ≤ t → t ≤ u → d u ≤ d t) {n : ℕ} (hp : 1 ≤ n) (hb : n ≤ T.A) :
    T.law.E (fun u => d (n*T.time u) - d ((n+1)*T.time u)) ≤
      3 / ((n:ℝ)*T.L) * d 1 := by
  let r := (2*T.A+n-1)/n
  have hr : 2*T.A ≤ n*r := by
    unfold r
    have h := Nat.div_add_mod (2*T.A+n-1) n
    have h' := Nat.mod_lt (2*T.A+n-1) hp
    omega
  have hr' : n*r ≤ 3*T.A := (Nat.mul_div_le _ _).trans (by omega)
  let t (j i : ℕ) := 2^j * (T.A+i)
  let f (j i : ℕ) := d (n*t j i)
  have ht (j i) : 1 ≤ t j i := by
    have := T.hA
    exact Nat.mul_pos (by positivity) (by omega)
  have hrow (j : ℕ) :
      ∑ i : Fin T.A, (d (n*t j i.val) - d ((n+1)*t j i.val)) ≤
        ∑ i ∈ range r, (f j i - f (j+1) i) := by
    calc
      _ ≤ ∑ i ∈ range T.A, (f j i - f j (r+i)) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine sum_le_sum fun i _ => sub_le_sub_left ?_ _
        refine ha _ _ (Nat.mul_pos (by omega) (ht j i.val)) ?_
        dsimp only [t]
        rw [mul_left_comm (n+1),mul_left_comm n]
        apply Nat.mul_le_mul_left
        have hi := i.isLt
        nlinarith
      _ = _ := range_shift (f j) _ _
      _ ≤ _ := by
        refine sum_le_sum fun i _ => sub_le_sub_left ?_ _
        refine ha _ _ (Nat.mul_pos hp (ht _ _)) (Nat.mul_le_mul_left n ?_)
        dsimp only [t]
        rw [pow_succ,mul_assoc]
        exact Nat.mul_le_mul_left _ (by omega)
  rw [law_E,div_le_iff₀ T.size_pos,Fintype.sum_prod_type]
  calc
    _ ≤ ∑ j : Fin T.L, ∑ i ∈ range r, (f j.val i - f (j.val+1) i) :=
      sum_le_sum fun j _ => hrow j.val
    _ ≤ ∑ _ ∈ range r, d 1 := by
      rw [sum_comm]
      refine sum_le_sum fun i _ => ?_
      rw [Fin.sum_univ_eq_sum_range (fun j => f j i - f (j+1) i),sum_range_sub' (fun j => f j i)]
      exact (sub_le_self _ (hn _ (Nat.mul_pos hp (ht _ _)))).trans
        (ha _ _ le_rfl (Nat.mul_pos hp (ht _ _)))
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul]
      have hnr : (0:ℝ) < n := Nat.cast_pos.mpr hp
      have hL : (0:ℝ) < T.L := Nat.cast_pos.mpr T.hL
      have hrr : (n:ℝ) * r ≤ 3 * T.A := by exact_mod_cast hr'
      field_simp
      linarith [mul_le_mul_of_nonneg_right hrr (hn 1 le_rfl)]

end Grid

namespace Kernel
variable {G : Type} [Fintype G] [AddCommGroup G] {η : Law G} (W : Kernel η) (T : Grid)

/-- The same mean additivity bound holds after any integer dilation
of the grid. -/
theorem additivity_mul (h : G) {n : ℕ} (hn : 1 ≤ n) :
    T.law.E (fun u => η.E (W.defect (n*T.time u) h)) ≤ T.err (W.D 1 h) := by
  let d (t : ℕ) := W.D (n*t) h
  let f (u : T.Index) := W.D (n*T.time u) h - W.D (n*T.time u+1) h
  have hf (u) : 0 ≤ f u := W.drop_nn (Nat.mul_pos hn (T.time_pos u)) _
  have hd : T.law.E f ≤ W.D 1 h / (T.L * (T.A:ℝ)) := by
    have hp (t u) (ht : 1 ≤ t) (h : t ≤ u) : d u ≤ d t :=
      W.D_anti (Nat.mul_pos hn ht) (Nat.mul_le_mul_left n h) _
    have hdrop := T.drop d (fun _ ht => W.D_nonneg (Nat.mul_pos hn ht) _)
      (fun _ ht => hp _ _ ht (Nat.le_succ _))
    refine le_trans ?_ (hdrop.trans (div_le_div_of_nonneg_right
      (W.D_anti le_rfl (by rw [mul_one]; exact hn) h) T.size_pos.le))
    refine T.law.E_mono fun u _ => sub_le_sub_left ?_ _
    exact W.D_anti (by omega) (by rw [Nat.mul_succ]; omega) _
  have hs := T.law.E_sqrt_le hf
  refine (T.law.E_mono (g := fun u => 16 * (2 * √(f u) + f u))
    (fun u _ => W.defect_bound (Nat.mul_pos hn (T.time_pos u)) h)).trans ?_
  rw [E_mul_left,E_add,E_mul_left,Grid.err]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (hs.trans (sqrt_le_sqrt hd)) zero_le_two) hd) (by norm_num)

theorem telescoping_fine (h : G) {n : ℕ} (hn : 1 ≤ n) (hb : n ≤ T.A) :
    T.law.E (fun u => W.D (n*T.time u) h - W.D ((n+1)*T.time u) h) ≤
      3 / ((n:ℝ)*T.L) * W.D 1 h :=
  T.fine (fun t => W.D t h) (fun _ ht => W.D_nonneg ht h)
    (fun _ _ ht hu => W.D_anti ht hu h) hn hb

end Kernel
end LogRank.Heat
