module
public import LogRank.DyadicRestrict.Projection

/-!
# Hidden entropy separates distinct translates
-/

@[expose] public section
noncomputable section
namespace LogRank.Dyadic.Rectangle
open Entropy Entropy.Law Finset Real
open scoped Classical ComplexConjugate

open Park

variable {G : Type} [AddCommGroup G] [Fintype G]

lemma sum_right (a : G) (f : G → ℝ) : ∑ z, f (z+a) = ∑ z, f z := by
  simp_rw [add_comm _ a]
  exact sum_shift a f

/-- In a binary group any two given elements agree modulo some subgroup
of order at most two. -/
lemma same_line (hb : ∀ x : G, x+x=0) (a b : G) :
    ∃ U : AddSubgroup G, size U ≤ log 2 ∧
      QuotientAddGroup.mk' U a = QuotientAddGroup.mk' U b := by
  let t := a-b
  let U : AddSubgroup G :=
    { carrier := {x : G | x = 0 ∨ x = t}
      zero_mem' := Or.inl rfl
      add_mem' := by
        rintro x y (rfl|rfl) (rfl|rfl) <;> simp [hb]
      neg_mem' := by
        rintro x (rfl|rfl)
        · exact Or.inl neg_zero
        · exact Or.inr ((neg_eq_iff_add_eq_zero).mpr (hb t)) }
  refine ⟨U,?_,?_⟩
  · let φ : U → Bool := fun x => decide (x.val = 0)
    have hi : Function.Injective φ := by
      intro x y he
      apply Subtype.ext
      have hf : x.val = 0 ↔ y.val = 0 := by
        change decide (x.val = 0) = decide (y.val = 0) at he
        rw [← decide_eq_true_iff (p := x.val = 0), ← decide_eq_true_iff (p := y.val = 0), he]
      rcases x.property with hx|hx <;> rcases y.property with hy|hy
      · rw [hx,hy]
      · exact hx.trans (hf.mp hx).symm
      · exact (hf.mpr hy).trans hy.symm
      · rw [hx,hy]
    have hh : Nat.card U ≤ 2 := by simpa using Nat.card_le_card_of_injective φ hi
    have hp : 0 < Nat.card U := Nat.card_pos
    exact log_le_log (by positivity) (by exact_mod_cast hh)
  · rw [← sub_eq_zero,← map_sub]
    exact (QuotientAddGroup.eq_zero_iff _).mpr (Or.inr rfl)

variable {p w : Law G} {L : ℝ} {T N : ℕ}

lemma surprise_nonneg (U : AddSubgroup G) (hw : ∀ x, 0 < w x) (z : G) :
    0 ≤ surprise U w z :=
  sub_nonneg.mpr (log_le_log (hw z) (w.le_push _ _))

lemma separation (U : AddSubgroup G) (hw : ∀ x, 0 < w x)
    {a b : G} (hne : a ≠ b)
    (he : QuotientAddGroup.mk' U a = QuotientAddGroup.mk' U b) :
    2 - 4 * hidden w U ≤ ∑ z, |w (z+a) - w (z+b)| := by
  have hh (z : G) :
      w (z+a) + w (z+b) - 2 * (w (z+a) * surprise U w (z+a) +
        w (z+b) * surprise U w (z+b)) ≤ |w (z+a) - w (z+b)| := by
    have hs := surprise_pair U hw (x := z+a) (y := z+b)
      (fun h => hne (add_left_cancel h)) (by rw [map_add,map_add,he])
    rcases le_total (w (z+a)) (w (z+b)) with h|h
    · have hx := mul_le_mul_of_nonneg_left hs (w.nn (z+a))
      have hy := mul_le_mul_of_nonneg_right h (surprise_nonneg U hw (z+b))
      linarith only [hx,hy,neg_le_abs (w (z+a) - w (z+b))]
    · have hx := mul_le_mul_of_nonneg_left hs (w.nn (z+b))
      have hy := mul_le_mul_of_nonneg_right h (surprise_nonneg U hw (z+a))
      linarith only [hx,hy,le_abs_self (w (z+a) - w (z+b))]
  refine le_trans ?_ (sum_le_sum fun z _ => hh z)
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_add_distrib,
    sum_right a w,sum_right b w,w.total,
    sum_right a (fun x => w x * surprise U w x),
    sum_right b (fun x => w x * surprise U w x),← surprise_mean U w,E]
  exact le_of_eq (by ring)

lemma line_hidden (hr : Regular p w N T L) (hL : 2 ≤ L) (ht : 1 ≤ T)
    (U : AddSubgroup G) (hu : size U ≤ log 2) {i : ℕ} (hi : i < N) :
    hidden (w.walk (2^i)) U ≤ 1/4 := by
  have ho : 1 ≤ L := by linarith
  have hs := (hr U (hu.trans (le_mul_of_one_le_left
    (log_nonneg (by norm_num)) (one_le_pow₀ ho)))).2
  rw [walk_walk] at hs
  have htop : 2^i ≤ topTime N := Nat.pow_le_pow_right (by decide) (by omega : i ≤ N-1)
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (htop.trans (Nat.le_mul_of_pos_left _ ht))
  rw [hj,walk_add] at hs
  refine (hidden_conv _ _ _).trans (hs.trans ?_)
  refine one_div_le_one_div_of_le (by norm_num) ?_
  exact le_trans (by norm_num : (4:ℝ) ≤ 2^11) (pow_le_pow_left₀ (by norm_num) hL 11)

lemma scale_separated (hr : Regular p w N T L) (hb : ∀ x : G, x+x=0)
    (hw : ∀ x, 0 < w x) (hL : 2 ≤ L) (ht : 1 ≤ T)
    {a b : G} (hne : a ≠ b) {i : ℕ} (hi : i < N) :
    1 ≤ ∑ z, |w.walk (2^i) (z+a) - w.walk (2^i) (z+b)| := by
  obtain ⟨U,hu,he⟩ := same_line hb a b
  refine le_trans ?_ (separation U (dyadic_pos hw i) hne he)
  linarith only [line_hidden hr hL ht U hu hi]

end LogRank.Dyadic.Rectangle
