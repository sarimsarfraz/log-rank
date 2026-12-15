module
public import LogRank.BobRank.Strip

/-!
# Hereditary column-constant rectangles give a protocol

At each stage the rank above one halves. The two deletion labels cost
at most 100(a+d) bits in total. The terminal matrix has rank at most
two, so Alice can identify her row using at most 2a bits.
-/

@[expose] public section
noncomputable section
namespace LogRank.Ordered.Rank
open Finset Fractional
open scoped Classical Matrix

variable {X Y : Type} {f : X → Y → ℝ}
  {S U : Finset X} {T W : Finset Y} {a d r n : ℕ}


open Real

lemma iterations (hh : Hereditary f S T a) (hd : rk f S T ≤ 2^d)
    (hn : rk f S T ≤ 2^n + 1) :
    BobOn f S T (a*2 + n * PowersPeel.bits (size a d) a) := by
  induction n generalizing S T with
  | zero =>
    rw [Nat.zero_mul,Nat.add_zero]
    exact direct hh hn
  | succ n ih =>
    obtain ⟨U,hu,W,hw,hU,hW,he⟩ := compress hh hd
    rw [Nat.succ_mul,← Nat.add_assoc]
    apply he
    have hp := PowersPeel.small_of_card (a:ℝ) hU hW
    refine (deletion ?_ hp).exchange
    intro A hA B hB
    have h₁ := hA.trans hu
    have h₂ := hB.trans hw
    refine ready ((rk_mono h₁ h₂).trans hn) (hereditary hh h₁ h₂) ?_
    intro C hC D hD hr
    exact ih (hereditary hh (hC.trans h₁) (hD.trans h₂))
      ((rk_mono (hC.trans h₁) (hD.trans h₂)).trans hd) hr

lemma bits (a : ℕ) (hd : 1 ≤ d) : PowersPeel.bits (size a d) a ≤ 100 * (a+d) := by
  have hs : 1 ≤ size a d := by unfold size; exact Nat.one_le_pow _ _ (by decide)
  have h := PowersPeel.bits_bound hs (Nat.cast_nonneg (α := ℝ) a)
  have hlog : log (2 * (size a d:ℝ)) ≤ a + 2*(d:ℝ) + 2 := by
    rw [size,Nat.cast_pow,Nat.cast_ofNat,← pow_succ',log_pow]
    have h₂ : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    refine (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)).trans_eq ?_
    push_cast
    ring
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h' : (PowersPeel.bits (size a d) a:ℝ) ≤ 100*((a:ℝ)+d) := by
    linarith only [h,hlog,hd',Nat.cast_nonneg (α := ℝ) a]
  exact_mod_cast h'

theorem explicit (hh : Hereditary f S T a) (hd : 1 ≤ d) (hr : rk f S T ≤ 2^d) :
    BobOn f S T (102*d*(a+d)) := by
  apply (iterations hh hr (n := d) (hr.trans (Nat.le_succ _))).mono
  have hh' : a ≤ d*(a+d) := (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ hd)
  have hp := Nat.mul_le_mul_left d (bits a hd)
  nlinarith only [hh',hp]

end LogRank.Ordered.Rank

namespace LogRank.Ordered

theorem rectangle_protocol : RectangleProtocol :=
  ⟨102,fun _ _ _ _ _ hd hr hh => Rank.explicit hh hd hr⟩

end LogRank.Ordered
