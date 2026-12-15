module
public import LogRank.Alphabet.Bits
public import LogRank.AlphabetSpec

/-! Parity trees with a value at each leaf. -/
@[expose] public section
noncomputable section
namespace LogRank.Alphabet
open Finset Matrix Module Real
open scoped Classical

variable {X Y : Type} {ι K : Type*} [Field K] {m n : ℕ}

variable {G Z : Type} [AddCommGroup G]

lemma pad {g : G → Z} (h : ValueParityTree g n) (m : ℕ) :
    ValueParityTree g (m+n) := by
  induction h with
  | leaf z _ => exact .leaf z _
  | ask q F n _ ih => rw [← Nat.add_assoc]; exact .ask q F (m+n) ih

lemma follow {g : G → Bool} (h : ParityTree g n)
    (F : Bool → G → Z) (hF : ∀ b, ValueParityTree (F b) m) :
    ValueParityTree (fun x => F (g x) x) (m+n) := by
  induction h with
  | leaf c a => simpa only [Nat.add_comm a m] using pad (hF c) a
  | ask q H a _ ih =>
    rw [← Nat.add_assoc]
    exact .ask q (fun z x => F (H z x) x) (m+a) ih

theorem parity_bits (F : G → Fin m → Bool)
    (d : (Fin m → Bool) → Z) (h : ∀ i, ParityTree (fun x => F x i) n) :
    ValueParityTree (fun x => d (F x)) (m*n) := by
  induction m with
  | zero =>
    have h₀ : ∀ x, F x = fun _ => false := fun _ => Subsingleton.elim _ _
    simp_rw [h₀]
    exact .leaf _ _
  | succ m ih =>
    have ht (b : Bool) := ih (fun x => Fin.tail (F x))
      (fun s => d (Fin.cons b s)) (fun i => h i.succ)
    rw [Nat.succ_mul]
    simpa only [Fin.cons_self_tail] using
      follow (h 0) (fun b x => d (Fin.cons b (Fin.tail (F x)))) ht

lemma round_cost {a : ℝ} (ha : 0 ≤ a) (t : ℕ) :
    ((t * ⌊a⌋₊:ℕ):ℝ) ≤ t * a := by
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (Nat.floor_le ha) (Nat.cast_nonneg _)

theorem parity [Fintype G] [Nonempty Z] {f : G → Z} {b : ℕ} (hb : (univ.image f).card ≤ b)
    {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ e : Z → Bool, ∃ k, ParityTree (e ∘ f) k ∧ (k:ℝ) ≤ a) :
    ∃ k, ValueParityTree f k ∧ (k:ℝ) ≤ (Nat.clog 2 b:ℝ)*a := by
  obtain ⟨e,d,hd⟩ := code _ hb
  have hp (i) : ParityTree (fun x => e (f x) i) ⌊a⌋₊ := by
    obtain ⟨k,hk,hc⟩ := h (fun z => e z i)
    exact hk.mono (Nat.le_floor hc)
  have he (x) : d (e (f x)) = f x := hd _ (mem_image_of_mem _ (mem_univ _))
  refine ⟨_,?_,round_cost ha (Nat.clog 2 b)⟩
  simpa only [he] using parity_bits (fun x => e (f x)) d hp

end LogRank.Alphabet
