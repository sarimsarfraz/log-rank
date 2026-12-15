module
public import LogRank.Alphabet.Parity
public import LogRank.Alphabet.Recode
public import LogRank.ChartSpec
public import LogRank.Stretched.Sign.Covers

/-! Transfer a sign protocol to a finite real or complex alphabet. -/
@[expose] public section
noncomputable section
namespace LogRank.Alphabet
open Finset Matrix Module Real
open scoped Classical

variable {X Y : Type} {ι K : Type*} [Field K] {m n : ℕ}

variable {G : Type} [Group G] [Fintype G] {P : GroupProperty} {C : ℝ} {b : ℕ}

def cost (C : ℝ) (r : ℕ) := exp (C * log (2*(r:ℝ))^(2/3:ℝ))

lemma cost_mono (hC : 0 ≤ C) : Monotone (cost C) := by
  intro r s h
  have h₀ (n : ℕ) : 0 ≤ log (2*(n:ℝ)) := by
    rcases Nat.eq_zero_or_pos n with hn|hn
    · simp [hn]
    exact log_nonneg (by have := Nat.one_le_cast (α := ℝ) |>.mpr hn; linarith)
  have he : log (2*(r:ℝ)) ≤ log (2*(s:ℝ)) := by
    rcases Nat.eq_zero_or_pos r with hr|hr
    · simpa [hr] using h₀ s
    exact log_le_log (by positivity) (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by norm_num))
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (h₀ r) he (by norm_num)) hC)

lemma bit_rank {f : G → ℂ} (hb : (univ.image f).card ≤ b) (e : ℂ → Bool) :
    (productMatrix (e ∘ f)).rank ≤
      recodedRank b (Matrix.of fun x y => f (x*y)).rank :=
  binary (n := b-1) (Matrix.of fun x y => f (x*y)) e (univ.image f)
    (fun _ _ => mem_image_of_mem _ (mem_univ _)) (by omega)

theorem group_of_sign (hC : 0 ≤ C) (h : Products.RankBudget P (cost C)) :
    GroupAlphabet P C := by
  intro b G _ _ hG f hb
  obtain ⟨e,d,hd⟩ := code _ hb
  let a := cost C (recodedRank b (Matrix.of fun x y => f (x*y)).rank)
  have hp (i) : Protocol (fun x y => e (f (x*y)) i) ⌊a⌋₊ := by
    let t : ℂ → Bool := fun z => e z i
    obtain ⟨k,hk,hc⟩ := h G hG (t ∘ f)
    exact hk.mono (Nat.le_floor (hc.trans (cost_mono hC (bit_rank hb t))))
  have he (x) : d (e (f x)) = f x := hd _ (mem_image_of_mem _ (mem_univ _))
  refine ⟨_,?_,round_cost (a := a) (exp_pos _).le (Nat.clog 2 b)⟩
  simpa only [he] using protocol_bits (fun x y => e (f (x*y))) d hp

theorem real_of_complex (h : GroupAlphabet P C) : RealGroupAlphabet P C := by
  intro b G _ _ hG f hb
  have hc : (univ.image (fun x => (f x:ℂ))).card ≤ b := by
    rw [show (fun x => (f x:ℂ)) = Complex.ofReal ∘ f from rfl,← image_image]
    exact card_image_le.trans hb
  obtain ⟨k,hk,hcost⟩ := h b G hG _ hc
  let M := Matrix.of fun x y => f (x*y)
  change (k:ℝ) ≤ alphabetCost C b (Complex.ofRealHom.mapMatrix M).rank at hcost
  rw [rank_complexify] at hcost
  exact ⟨k,hk.map Complex.re,hcost⟩

theorem all_of_sign (h : FiniteGroupTwoThirds) : AllGroupAlphabets := by
  obtain ⟨C,hC,h⟩ := h
  have hc : GroupAlphabet (fun _ _ => True) C :=
    group_of_sign (by linarith) fun G _ _ _ => h G
  exact ⟨C,hC,hc,real_of_complex hc⟩

end LogRank.Alphabet
