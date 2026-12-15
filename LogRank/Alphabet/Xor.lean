module
public import LogRank.Alphabet.Parity
public import LogRank.Alphabet.Recode
public import LogRank.Lift
public import LogRank.LiftingRecursion
public import LogRank.TwoThirds.Abelian

/-! Finite-alphabet XOR lifting and parity bounds. -/
@[expose] public section
noncomputable section
namespace LogRank.Alphabet
open Finset Matrix Module Real
open scoped Classical

variable {X Y : Type} {ι K : Type*} [Field K] {m n : ℕ}

variable {G : Type} [AddCommGroup G] [Fintype G] {b : ℕ}

theorem sparsity_real {f : G → ℝ} (hb : (univ.image f).card ≤ b) (e : ℝ → Bool) :
    sparsity (e ∘ f) ≤ recodedRank b (Matrix.of fun x y => f (x+y)).rank := by
  rw [← rank_identity G]
  exact recode (n := b-1) (Matrix.of fun x y => f (x+y))
    (fun _ v => sign (e v)) (fun _ => univ.image f)
    (fun x y => mem_image_of_mem _ (mem_univ _)) (fun _ => by omega)

lemma log_power {r s : ℕ} (hr : 0 < r) (h : r ≤ s) :
    log (2*(r:ℝ))^4 ≤ log (2*(s:ℝ))^4 :=
  pow_le_pow_left₀ (by linarith only [TwoThirds.half_le_log hr])
    (log_le_log (by positivity) (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by norm_num))) _

theorem xor_lift (h : XorLifting) : XorAlphabetLifting := by
  obtain ⟨C,hC,hl⟩ := h
  refine ⟨C,hC,?_⟩
  intro b n f D hb hp
  refine parity hb (by positivity) fun e => ?_
  obtain ⟨k,hk,hc⟩ := hl n (e ∘ f) D (from_value e hp)
  exact ⟨k,hk,hc.trans (mul_le_mul_of_nonneg_left
    (log_power (sparsity_pos _) (sparsity_real hb e)) (by positivity))⟩

theorem xor : XorAlphabetTwoThirds := by
  intro b n f hb
  refine parity hb (by exact (exp_pos _).le) fun e => ?_
  obtain ⟨k,hk,hc⟩ := xor_two_thirds n (e ∘ f)
  exact ⟨k,hk,hc.trans (twoThirdsCost_mono (sparsity_real hb e))⟩

end LogRank.Alphabet

namespace LogRank

theorem xor_alphabet_lifting : XorAlphabetLifting := Alphabet.xor_lift (lifting_of_step lift_step)

theorem xor_alphabet_two_thirds : XorAlphabetTwoThirds := Alphabet.xor

end LogRank
