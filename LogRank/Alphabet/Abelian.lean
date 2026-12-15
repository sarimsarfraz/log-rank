module
public import LogRank.Alphabet.Parity
public import LogRank.Alphabet.Recode
public import LogRank.TwoThirds.Abelian
public import LogRank.Range

/-! Optimal bit count for separately recoding a finite output alphabet. -/
@[expose] public section
noncomputable section
namespace LogRank.Alphabet
open Finset Matrix Module Real
open scoped Classical

variable {X Y : Type} {ι K : Type*} [Field K] {m n : ℕ}

variable {G : Type} [AddCommGroup G] [Fintype G] {b : ℕ}

lemma sparsity_complex {f : G → ℂ} (hb : (univ.image f).card ≤ b) (e : ℂ → Bool) :
    sparsity (e ∘ f) ≤ recodedRank b (complexSparsity f) := by
  rw [← rank_identity G,← complex_rank_identity]
  exact binary (n := b-1) (complexMatrix f) e (univ.image f)
    (fun _ _ => mem_image_of_mem _ (mem_univ _)) (by omega)

theorem abelian : AbelianAlphabetTwoThirds := by
  intro b G _ _ f hb
  obtain ⟨e,d,hd⟩ := code _ hb
  let a := twoThirdsCost (recodedRank b (complexSparsity f))
  have h (i) : CharacterTree (fun x => e (f x) i) ⌊a⌋₊ := by
    let t : ℂ → Bool := fun z => e z i
    obtain ⟨k,hk,hc,_⟩ := abelian_two_thirds G (t ∘ f)
    exact hk.mono (Nat.le_floor (hc.trans (twoThirdsCost_mono (sparsity_complex hb t))))
  have he (x) : d (e (f x)) = f x := hd _ (mem_image_of_mem _ (mem_univ _))
  have hp : ValueTree f (Nat.clog 2 b * ⌊a⌋₊) := by
    simpa only [he] using tree_bits (fun x => e (f x)) d h
  have hc : ((Nat.clog 2 b * ⌊a⌋₊:ℕ):ℝ) ≤ alphabetCost (10^17) b (complexSparsity f) :=
    round_cost (a := a) (exp_pos _).le _
  refine ⟨_,hp,hc,hp.protocol,?_⟩
  rw [Nat.cast_mul,Nat.cast_ofNat,complex_rank_identity]
  exact mul_le_mul_of_nonneg_left hc (by norm_num)

end LogRank.Alphabet

namespace LogRank

theorem abelian_alphabet_two_thirds : AbelianAlphabetTwoThirds := Alphabet.abelian

end LogRank
