module
public import LogRank.PPTSim.Rows

/-! Exact fixed-length binary encoders and decoders for a total Boolean table. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Sim
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X Y I J K L : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Fintype K] [Fintype L]


/-- A deterministic message of exactly k bits sent by the row player suffices. -/
def Sends (f : X → Y → Bool) (k : ℕ) : Prop :=
  ∃ (send : X → Fin k → Bool) (read : (Fin k → Bool) → Y → Bool),
    ∀ x y, read (send x) y = f x y

lemma sends_of_card (f : X → Y → Bool) {k : ℕ} (h : (univ.image f).card ≤ 2^k) :
    Sends f k := by
  let R := univ.image f
  have hc : Fintype.card (↥R) ≤ Fintype.card (Fin k → Bool) := by
    rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    exact h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let row (x : X) : ↥R := ⟨f x,mem_image_of_mem f (mem_univ _)⟩
  let read (w : Fin k → Bool) (y : Y) : Bool :=
    if hw : ∃ r : ↥R, e r = w then hw.choose.val y else false
  refine ⟨fun x => e (row x),read,fun x y => ?_⟩
  have hw : ∃ r : ↥R, e r = e (row x) := ⟨_,rfl⟩
  rw [show read (e (row x)) y = hw.choose.val y from dite_eq_left hw,e.injective hw.choose_spec]

def binaryLength (B : ℝ) := ⌊2*B / log 2⌋₊

lemma binaryLength_le {B : ℝ} (hB : 0 ≤ B) : (binaryLength B : ℝ) ≤ 2*B/log 2 := by
  have ht := log_pos (show (1:ℝ) < 2 by norm_num)
  exact Nat.floor_le (by positivity)

lemma pow_binaryLength {n : ℕ} {B : ℝ} (hn : log n ≤ B) : n ≤ 2^(binaryLength B) := by
  rcases le_or_gt n 1 with hs|hs
  · exact hs.trans (Nat.one_le_pow _ _ (by norm_num))
  have h2 := log_pos (show (1:ℝ) < 2 by norm_num)
  have h : (2:ℝ) ≤ n := by exact_mod_cast hs
  have he := log_le_log (by norm_num : (0:ℝ) < 2) h
  have hf : 2*B < ((binaryLength B : ℝ) + 1)*log 2 :=
    (div_lt_iff₀ h2).mp (Nat.lt_floor_add_one _)
  have hn' : (n:ℝ) ≤ (2:ℝ)^binaryLength B := by
    rw [← log_le_log_iff (by linarith only [h]) (by positivity),log_pow]
    linarith only [he,hn,hf]
  exact_mod_cast hn'

lemma sends_of_log (f : X → Y → Bool) {B : ℝ} (h : log (univ.image f).card ≤ B) :
    Sends f (binaryLength B) :=
  sends_of_card f (pow_binaryLength h)

end LogRank.PPT.Sim
