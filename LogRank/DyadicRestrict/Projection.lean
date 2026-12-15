module
public import LogRank.DyadicRestrict.Spec

/-!
# Pushing a walk through an additive map and charging the two entropy terms
-/

@[expose] public section
noncomputable section
namespace LogRank.Dyadic
open Entropy Entropy.Law Finset Real
open scoped Classical ComplexConjugate

variable {A B : Type} [Fintype A] [AddCommGroup A] [Fintype B] [AddCommGroup B]
    {w p : Law A} {ε : ℝ}

theorem push_pos (φ : A →+ B) (hs : Function.Surjective φ) (hw : ∀ x, 0 < w x)
    (y : B) : 0 < w.push φ y := by
  obtain ⟨x,rfl⟩ := hs y
  exact (hw x).trans_le (w.le_push _ _)

theorem push_walk (φ : A →+ B) (w : Law A) (n : ℕ) :
    (w.walk n).push φ = (w.push φ).walk n := by
  induction n with
  | zero =>
    apply ext_E
    intro f
    simp [E_push]
  | succ n ih =>
    rw [walk_succ,walk_succ,Park.push_conv,ih]

theorem D_push_le (φ : A →+ B) (hw : ∀ x, 0 < w x) (a : A) :
    D (w.push φ) (φ a) ≤ D w a := by
  have hs : (w.shift a).push φ = (w.push φ).shift (φ a) := by
    apply ext_E
    intro f
    simp only [E_push,E_shift,map_add]
  rw [D,← hs,D]
  exact KL_push_le (μ := w.shift a) (ν := w) (fun _ _ => hw _) _

theorem price_push_le (φ : A →+ B) (hw : ∀ x, 0 < w x) (N : ℕ) (a : A) :
    price (w.push φ) N (φ a) ≤ price w N a := by
  refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _)
  rw [← push_walk]
  exact D_push_le _ (dyadic_pos hw i) _

theorem fee_push_le (φ : A →+ B) (w : Law A) (N T : ℕ) (hε : 0 ≤ ε) :
    fee (w.push φ) N T ε ≤ fee w N T ε := by
  rw [fee,fee,← push_walk,← push_walk]
  exact add_le_add (mul_le_mul_of_nonneg_left (H_push_le _ _) (by positivity))
    (mul_le_mul_of_nonneg_left (H_push_le _ _) (by positivity))

theorem Z_push_le (φ : A →+ B) (p : Law A) (hw : ∀ x, 0 < w x) (N : ℕ) :
    Z (p.push φ) (w.push φ) N ≤ Z p w N := by
  rw [Z,E_push,Z]
  exact p.E_mono fun a _ => exp_le_exp.mpr (price_push_le _ hw N a)

theorem potential_push_le (φ : A →+ B) (p : Law A) (hw : ∀ x, 0 < w x) (N T : ℕ)
    (hε : 0 ≤ ε) :
    potential (p.push φ) (w.push φ) N T ε ≤ potential p w N T ε :=
  add_le_add (log_le_log (Z_pos _ _ _) (Z_push_le φ p hw N)) (fee_push_le φ _ _ _ hε)

open Park

/-- The fee drops by exactly the prescribed hidden entropies. -/
theorem fee_proj (U : AddSubgroup A) (w : Law A) (N T : ℕ) (ε : ℝ) :
    fee w N T ε - fee (proj U w) N T ε =
      ε / 2 * hidden (w.walk (topTime N)) U +
      ε / (2 * (T:ℝ)) * hidden ((w.walk (topTime N)).walk T) U := by
  simp only [fee,Park.hidden,proj,push_walk]
  ring

theorem push_pair (w : Law A) (φ : A →+ B) {x y : A} (hne : x ≠ y) (he : φ x = φ y) :
    w x + w y ≤ w.push φ (φ x) := by
  rw [push_apply,E]
  let f := fun a => w a * (if φ a = φ x then (1:ℝ) else 0)
  calc
    _ = ∑ a ∈ ({x,y} : Finset A), f a := by simp [hne,f,he]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ =>
      mul_nonneg (w.nn a) (by split <;> simp)

/-- Negative log posterior mass of the current point given its coset. -/
def surprise (U : AddSubgroup A) (w : Law A) (x : A) : ℝ :=
  log (proj U w (QuotientAddGroup.mk' U x)) - log (w x)

lemma surprise_mean (U : AddSubgroup A) (w : Law A) :
    w.E (surprise U w) = hidden w U := by
  unfold surprise
  rw [E_sub, ← E_push w (QuotientAddGroup.mk' U) (fun y => log (proj U w y)), E_log]
  change (proj U w).E (fun y => log (proj U w y)) - -w.H = _
  rw [E_log, Park.hidden]
  ring

lemma D_proj (U : AddSubgroup A) (w : Law A) (a : A) :
    D w a - D (proj U w) (QuotientAddGroup.mk' U a) =
    w.E (fun x => surprise U w (x+a)) - hidden w U := by
  rw [← surprise_mean, D_eq,D_eq,proj,E_push,← E_sub,← E_sub]
  refine w.E_congr fun x _ => ?_
  simp only [surprise,proj,map_add]
  ring

lemma surprise_pair (U : AddSubgroup A) (hw : ∀ x, 0 < w x)
    {x y : A} (hne : x ≠ y) (he : QuotientAddGroup.mk' U x = QuotientAddGroup.mk' U y) :
    1 ≤ surprise U w x + surprise U w y := by
  let t := proj U w (QuotientAddGroup.mk' U x)
  have hs : w x + w y ≤ t := push_pair w _ hne he
  have ht : 0 < t := (add_pos (hw _) (hw _)).trans_le hs
  have hai (a : A) : log (w a) - log t ≤ w a/t - 1 := by
    rw [← log_div (hw a).ne' ht.ne']
    exact log_le_sub_one_of_pos (div_pos (hw _) ht)
  have hu : w x/t + w y/t ≤ 1 := by rw [← add_div,div_le_one ht]; exact hs
  unfold surprise
  rw [← he]
  change 1 ≤ (log t - log (w x)) + (log t - log (w y))
  linarith only [hu,hai x,hai y]


theorem D_proj_pair (U : AddSubgroup A) (hw : ∀ x, 0 < w x)
    {a b : A} (hne : a ≠ b)
    (he : QuotientAddGroup.mk' U a = QuotientAddGroup.mk' U b) :
    1 - 2 * Park.hidden w U ≤ D w a - D (proj U w) (QuotientAddGroup.mk' U a) +
      (D w b - D (proj U w) (QuotientAddGroup.mk' U b)) := by
  rw [D_proj,D_proj,sub_add_sub_comm,← E_add,two_mul]
  refine sub_le_sub ?_ le_rfl
  refine w.le_E_of_forall_le fun x _ => surprise_pair U hw ?_ ?_
  · exact fun h => hne (add_left_cancel h)
  · rw [map_add,map_add,he]

/-- A letter's loss of price under projection of the noise. -/
def drop (U : AddSubgroup A) (w : Law A) (N : ℕ) (a : A) : ℝ :=
  price w N a - price (proj U w) N (QuotientAddGroup.mk' U a)

lemma drop_nonneg (U : AddSubgroup A) (hw : ∀ x, 0 < w x) (N : ℕ) (a : A) :
    0 ≤ drop U w N a :=
  sub_nonneg.mpr (price_push_le _ hw _ _)

/-- For two distinct letters in the same fiber there is a uniform lower bound on
their *combined* loss. This avoids choosing separate representatives at each scale. -/
theorem drop_pair (U : AddSubgroup A) (hw : ∀ x, 0 < w x) {N : ℕ} (hn : 1 ≤ N)
    {a b : A} (hne : a ≠ b)
    (he : QuotientAddGroup.mk' U a = QuotientAddGroup.mk' U b) :
    1 - 2 * Park.hidden (w.walk (topTime N)) U ≤ drop U w N a + drop U w N b := by
  unfold drop price
  simp only [← sub_div, ← add_div, ← sum_sub_distrib, ← sum_add_distrib, proj, ← push_walk]
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  rw [le_div_iff₀ hn']
  rw [show (1 - 2 * Park.hidden (w.walk (topTime N)) U) * (N:ℝ) = ∑ _i ∈ range N, (1 - 2 * Park.hidden (w.walk (topTime N)) U)
    from (by simp; ring)]
  refine sum_le_sum fun i hi => le_trans ?_ (D_proj_pair U (dyadic_pos hw i) hne he)
  have ht : 2^i ≤ topTime N := by
    have hi' := mem_range.mp hi
    exact Nat.pow_le_pow_right (by decide) (by omega : i ≤ N-1)
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le ht
  rw [hk,walk_add]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (hidden_conv _ _ _) (by norm_num)) _

end LogRank.Dyadic
