module
public import LogRank.IteratedTrace.Bridge
public import LogRank.Products.Protocol

/-! Communication price at a dyadic scale. -/
@[expose] public section
noncomputable section
namespace LogRank.IteratedTrace
open Finset Ordered Module
open scoped Classical

variable {X Y Z I : Type} {S A U B R : Finset X} {T Q : Finset Y}
  {a b c d e h k l m n p q r t u : ℕ}

variable {V W : Space X} {f g : X → ℝ} {D : I → Finset X} {F : X → Y → ℝ}
variable {χ : I → X → Bool} {i : I} {M : X → Y → Bool}

lemma logs_pow (N : ℕ) (hk : 0 < k) : logs (N^k) ≤ k*logs N + 1 := by
  apply Nat.clog_le_of_le_pow
  rw [pow_succ,mul_comm k, pow_mul]
  have hp : N^k ≤ (2^logs N)^k := Nat.pow_le_pow_left (lt_logs N).le _
  have hh : 1 ≤ logs N := logs_pos _
  have h₁ : 2 ≤ 2^logs N := Nat.le_self_pow (by omega) _
  have h₂ := Nat.le_self_pow hk.ne' (2^logs N)
  omega

lemma logs_double (N : ℕ) : logs (N*2) ≤ 2 * logs N := by
  apply Nat.clog_le_of_le_pow
  have ha : 2+N ≤ 2^logs N := Nat.le_pow_clog (by decide) _
  rw [mul_comm 2 (logs N),pow_mul]
  exact le_trans (by nlinarith : 2+N*2 ≤ (2+N)^2) (Nat.pow_le_pow_left ha _)

lemma price_le (N c : ℕ) (hk : 0 < k) (hq : 1 ≤ q) (hh : 1 ≤ h) :
    price k N q h 0 c + 1 ≤ c + 6*k*h*q*logs N := by
  have ha := logs_pow N hk
  have hN := logs_pos N
  have hp : 1 ≤ k*logs N := Nat.mul_pos hk hN
  have h₁ := Nat.mul_le_mul_left h (show 1+logs (N^k) ≤ 3*(k*logs N) by omega)
  have h₂ := Nat.le_mul_of_pos_left (h*(k*logs N)) hq
  have h₃ : 1 ≤ q*(h*(k*logs N)) := Nat.mul_pos hq (Nat.mul_pos hh hp)
  unfold price
  linarith only [h₁,h₂,h₃]

variable [Fintype X] [Fintype Y] [Fintype I]

theorem reduced [NeZero k] (hp : Ready D k (signs M) h univ univ V)
    (hd : finrank ℝ V ≤ d) (hh : 1 ≤ h) (hf : Finish (signs M) r c)
    (hr : d < (2^a)^h*(r+1)) :
    Protocol M (c + 6*k*h*2^a*logs (Fintype.card I)) := by
  have ha := lt_of_le_of_lt ((dim_le V univ).trans hd) hr
  have hg := (dyadic_reduction hp hf ha).univ
  exact (announce hg).mono (price_le _ _ (NeZero.pos _) (Nat.one_le_pow _ _ (by decide)) hh)

theorem dyadic_tradeoff [NeZero k] (hp : Ready D k (signs M) h univ univ V)
    (hd : finrank ℝ V ≤ d) (hh : 1 ≤ h) (hb : UpTo (d / (2^a)^h) c) :
    Protocol M (c + 6*k*h*2^a*logs (Fintype.card I)) := by
  apply reduced hp hd hh (hb.finish M)
  rw [mul_comm]
  exact (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)

theorem adaptive_tradeoff (hp : MultiplicativeWalk.Adaptive χ M V h)
    (hd : finrank ℝ V ≤ d) (hh : 1 ≤ h) (hb : UpTo (d / (2^a)^h) c) :
    Protocol M (c + 24*h*2^a*logs (Fintype.card I)) := by
  apply (dyadic_tradeoff (MWBridge.ready hp) hd hh hb).mono
  rw [Fintype.card_prod,Fintype.card_bool]
  exact Nat.add_le_add_left ((Nat.mul_le_mul_left _ (logs_double _)).trans (by ring_nf; exact le_rfl)) _

end LogRank.IteratedTrace
