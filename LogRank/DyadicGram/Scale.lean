module
public import LogRank.DyadicGram.Energy
public import LogRank.DyadicMoments.Main

/-!
# Amplification of a nonzero step in each block
-/

@[expose] public section
noncomputable section
namespace LogRank.Dyadic.Gram
open Entropy Entropy.Law Finset Real
open scoped Classical ComplexConjugate

open Moments Park.Many

variable {G : Type} [AddCommGroup G] [Fintype G]
variable {r N T : ℕ} {L : ℝ} {p w : Law G}

def rate (r : ℕ) (L : ℝ) := 96 * log (2*(r:ℝ)) / L

lemma choices (hr : 2 ≤ r) (hL : 1000 ≤ L) (hl : log (2*(r:ℝ)) ≤ L) :
    ∃ n b : ℕ, 1 ≤ n ∧ 1 ≤ b ∧ (((2*n)*b:ℕ):ℝ) ≤ L ∧
      r * exp 1 ≤ (16:ℝ)^(2*n) ∧ 16/(b:ℝ) ≤ rate r L := by
  let R := log (2*(r:ℝ))
  let n := ⌈2*R/5⌉₊
  let b := ⌊L/(2*n)⌋₊
  have hR : 1 ≤ R :=
    (le_log_iff_exp_le (by positivity)).mpr (exp_one_le.trans
      (by linarith only [show (2:ℝ) ≤ r by exact_mod_cast hr]))
  have hn₁ : 2*R/5 ≤ (n:ℝ) := Nat.le_ceil _
  have hn₂ : (n:ℝ) < 2*R/5 + 1 := Nat.ceil_lt_add_one (by linarith)
  have hp : 0 < (n:ℝ) := by linarith only [hn₁,hR]
  have hN : 0 < n := by exact_mod_cast hp
  have h₁ : 2*(n:ℝ) ≤ L := by change R ≤ L at hl; linarith only [hn₂,hl,hL]
  have hb : 1 ≤ b := Nat.le_floor (by rw [Nat.cast_one]; exact (one_le_div (by positivity)).mpr h₁)
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  have htop : (b:ℝ) ≤ L/(2*n) := Nat.floor_le (div_nonneg (by linarith) (by positivity))
  have hlow : L/(2*n) < (b:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨n,b,hN,hb,?_,?_,?_⟩
  · push_cast
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp htop
  · have hp' : 0 < (r:ℝ) := by exact_mod_cast (by omega : 0 < r)
    have ht : 2 ≤ log 16 := by
      rw [show (16:ℝ) = 2^4 by norm_num,log_pow]
      push_cast
      linarith only [Park.Family.half_log]
    have hs : R = log 2 + log r := log_mul (by norm_num) hp'.ne'
    rw [← log_le_log_iff (by positivity) (by positivity),
      log_mul hp'.ne' (exp_pos _).ne',log_exp,log_pow]
    push_cast
    linarith only [hs,Park.Family.half_log,hR,hn₁,
      mul_le_mul_of_nonneg_left ht hp.le]
  · have hpos : 0 < (b:ℝ) := by linarith
    have hL' : 0 < L := by linarith
    have hx := (div_lt_iff₀ (by positivity)).mp hlow
    have hy : ((b:ℝ)+1)*(2*n) ≤ 2*b*(3*R) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    rw [rate,div_le_div_iff₀ hpos hL']
    change 16 * L ≤ 96 * R * b
    linarith only [hx,hy]

/-- The diagonal removed from the price kernel. -/
def off (w : Law G) (N : ℕ) := cut (fun t => exp (-price w N t))

lemma power_bound (hreg : Regular p w N T L) (hb : ∀ x : G, x+x=0)
    (hw : ∀ x, 0 < w x) (hn : 1 ≤ N) (hL : 1000 ≤ L) (htop : (topTime N : ℝ) ≤ L)
    (ht : L^16 ≤ (T:ℝ)) (hq : (w.walk (topTime N)).H ≤ L^12)
    (he : ((w.walk (topTime N)).walk T).H ≤ L^29)
    {m b : ℕ} (hm : 1 ≤ m) (hb' : 1 ≤ b) (hu : ((m*b:ℕ):ℝ) ≤ L) :
    (b:ℝ)^m * power (off w N) m 0 ≤ exp 1 := by
  have : NeZero (m*b) := ⟨(Nat.mul_pos hm hb').ne'⟩
  refine (blocks (v := fun x => exp (-price w N x)) (fun _ => (exp_pos _).le)
    (by simp [price_zero]) m b 0).trans ?_
  exact zero_bound (Fin (m*b)) hreg hb hw hn hL htop ht hq he
    (by rw [Fintype.card_fin]; exact hu)

end LogRank.Dyadic.Gram
