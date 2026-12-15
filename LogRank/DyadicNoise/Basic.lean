module
public import LogRank.DyadicNoise.Spec

/-! Divergence decreases under convolution and the dyadic average lies between zero and D. -/
@[expose] public section
noncomputable section
namespace LogRank.Dyadic
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [Fintype G] [AddCommGroup G]

variable {w p : Law G} {N T t u : ℕ} {ε : ℝ}

theorem D_eq (w : Law G) (a : G) :
    D w a = w.E (fun x => log (w x) - log (w (x+a))) := w.KL_shift a

@[simp] lemma D_zero (w : Law G) : D w 0 = 0 := by simp [D_eq]

lemma walk_pos (hw : ∀ x, 0 < w x) (ht : 1 ≤ t) (x : G) : 0 < w.walk t x := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [walk_add, walk_one, conv_comm, conv_apply]
  obtain ⟨a, ha⟩ := (w.walk n).exists_pos
  exact (w.walk n).E_single_pos (fun _ => w.nn _) ha (hw _)

lemma dyadic_pos (hw : ∀ x, 0 < w x) (i : ℕ) (x : G) : 0 < w.walk (2 ^ i) x :=
  walk_pos hw (Nat.pow_pos (by decide)) _

lemma topTime_pos (N : ℕ) : 1 ≤ topTime N := Nat.pow_pos (by decide)

lemma D_nonneg (hw : ∀ x, 0 < w x) (a : G) : 0 ≤ D w a :=
  KL_nonneg (fun _ _ => hw _)

lemma shift_add (w : Law G) (a b : G) : (w.shift a).shift b = w.shift (a+b) := by
  apply ext_E
  simp [E_shift, add_assoc]

lemma conv_shift (w q : Law G) (a : G) : w ⊛ q.shift a = (w ⊛ q).shift a := by
  apply ext_E
  simp [E_conv, E_shift, add_assoc]

lemma shift_conv (w q : Law G) (a : G) : w.shift a ⊛ q = (w ⊛ q).shift a := by
  rw [conv_comm, conv_shift, conv_comm]

lemma bind_shift (w q : Law G) : w.bind q.shift = w ⊛ q := by
  apply ext_E
  simp [E_bind, E_shift, E_conv, add_comm]

lemma D_conv_le (hw : ∀ x, 0 < w x) (q : Law G) (a : G) : D (w ⊛ q) a ≤ D w a := by
  have h := KL_bind_le (show (w.shift a).AC w from fun _ _ => hw _) q.shift
  rw [bind_shift, bind_shift, shift_conv] at h
  exact h

lemma D_walk_anti (hw : ∀ x, 0 < w x) (ht : 1 ≤ t) (htu : t ≤ u) (a : G) :
    D (w.walk u) a ≤ D (w.walk t) a := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le htu
  rw [walk_add]
  exact D_conv_le (walk_pos hw ht) _ _

lemma D_walk_le (hw : ∀ x, 0 < w x) (ht : 1 ≤ t) (a : G) : D (w.walk t) a ≤ D w a := by
  simpa only [walk_one] using D_walk_anti hw le_rfl ht a

@[simp] lemma price_zero (w : Law G) (N : ℕ) : price w N 0 = 0 := by simp [price]

lemma price_nonneg (hw : ∀ x, 0 < w x) (N : ℕ) (a : G) : 0 ≤ price w N a :=
  div_nonneg (sum_nonneg fun i _ => D_nonneg (dyadic_pos hw i) a) (Nat.cast_nonneg _)

lemma price_le (hw : ∀ x, 0 < w x) (N : ℕ) (a : G) : price w N a ≤ D w a := by
  by_cases hn : N = 0
  · simpa [hn, price] using D_nonneg hw a
  rw [price, div_le_iff₀ (by positivity)]
  calc
    _ ≤ ∑ _ ∈ range N, D w a := sum_le_sum fun _ _ => D_walk_le hw (Nat.pow_pos (by decide)) _
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]

lemma D_le_mul_price (hw : ∀ x, 0 < w x) (hn : 1 ≤ N) (a : G) :
    D w a ≤ N * price w N a := by
  have hh := single_le_sum (f := fun i : ℕ => D (w.walk (2^i)) a)
    (fun i _ => D_nonneg (dyadic_pos hw i) _) (mem_range.mpr hn)
  rw [price, mul_div_cancel₀ _ (by positivity : (N:ℝ) ≠ 0)]
  simpa using hh

lemma one_le_Z (hw : ∀ x, 0 < w x) (p : Law G) (N : ℕ) : 1 ≤ Z p w N :=
  p.le_E_of_forall_le fun _ _ => Real.one_le_exp_iff.mpr (price_nonneg hw _ _)

lemma logZ_nonneg (hw : ∀ x, 0 < w x) (p : Law G) (N : ℕ) : 0 ≤ log (Z p w N) :=
  log_nonneg (one_le_Z hw p N)

lemma fee_nonneg (w : Law G) (N T : ℕ) (hε : 0 ≤ ε) : 0 ≤ fee w N T ε := by
  exact add_nonneg (mul_nonneg (by positivity) (H_nonneg _))
    (mul_nonneg (by positivity) (H_nonneg _))

lemma potential_nonneg (hw : ∀ x, 0 < w x) (p : Law G) (N T : ℕ) (hε : 0 ≤ ε) :
    0 ≤ potential p w N T ε := add_nonneg (logZ_nonneg hw _ _) (fee_nonneg _ _ _ hε)

lemma tilt_pos_iff {a : G} : 0 < tilt p w N a ↔ 0 < p a := by
  rw [tilt_apply, div_pos_iff_of_pos_right (Z_pos _ _ _), mul_pos_iff_of_pos_right (exp_pos _)]

end LogRank.Dyadic
