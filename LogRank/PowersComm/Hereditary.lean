module

public import LogRank.PowersComm.Iterate

/-!
# A common argument from hereditary bounds on the cheaper tensor span
-/

@[expose] public section
noncomputable section
namespace LogRank.Powers
open Entropy Entropy.Law PowersRank PowersPeel Fractional Matrix Finset Real
open scoped Classical Matrix

variable {X Y : Type} {g : Bool → ℝ} {f : X → Y → Bool}
  {M : Matrix X Y ℝ} {S : Finset X} {T : Finset Y}
  {m R s b : ℕ} {U V L A B C : ℝ}

structure Admissible (s m : ℕ) (U : ℝ) : Prop where
  large : 16 ≤ s
  lower : 1000 ≤ U
  upper : U ≤ log (s:ℝ)
  degree : 2 ≤ m
  grows : log (m:ℝ) ≤ U/128

lemma rank_large (hs : 2 ≤ s) (hh : 16 ≤ log (s:ℝ)) : 16 ≤ s := by
  have hp : 0 < (s:ℝ) := Nat.cast_pos.mpr (by omega)
  have hc : 16 ≤ (s:ℝ) := by linarith only [hh,log_le_sub_one_of_pos hp]
  exact_mod_cast hc

lemma degree_pos (M : Matrix X Y ℝ) {m : ℕ} [Fintype X] [Fintype Y]
    (hm : 1 ≤ m) (hr : 0 < M.rank) : 0 < (degree M m:ℝ) :=
  Nat.cast_pos.mpr (hr.trans_le (rank_le_degree M hm))

lemma Ternary.matrix (hg : Ternary g) (f : X → Y → Bool) : IntegerMatrix (encoding g f) :=
  fun _ _ => hg _

theorem hereditary_run [Fintype X] [Fintype Y] (red : RankReduction) (hd : Direct)
    (it : Iterate) (hi : Function.Injective g) (hg : Ternary g)
    {s₀ : ℕ} {bound : ℕ → ℝ} (hr : 2 ≤ (encoding g f).rank)
    (hh : Hereditary (encoding g f) m s₀ bound) (hc : (s₀:ℝ) ≤ C) {E : ℝ} (he : 1 ≤ E)
    (hstep : ∀ s : ℕ, 2 ≤ s → s ≤ (encoding g f).rank → C < log (s:ℝ) →
      ∃ U, Admissible s m U ∧ exp U ≤ E ∧
      allowance s m U < m*log (s:ℝ) - log (bound s)) :
    ∃ n : ℕ, Protocol f n ∧ (n:ℝ) ≤ exp (C+1) + 10^5 * E * height (encoding g f).rank ^ 2 := by
  refine run it hi hr he (exp_pos _).le ?_
  intro S T hs
  by_cases ht : log (rankOn (encoding g f) S T:ℝ) ≤ C
  · exact Or.inl (terminal_direct hd hi hs ht)
  right
  let M := encoding g f
  let s := rankOn M S T
  have hsR : s ≤ M.rank := rank_on_le M S T
  obtain ⟨U,h,hu,hb⟩ := hstep s hs hsR (not_le.mp ht)
  rcases red.both (hg.matrix f) S T h.large h.lower h.upper h.degree h.grows with hz|hz
  · exact hz.mono (penalty_le hs hsR hu)
  have hp : 0 < (s:ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le (by decide) hs)
  have hs₀ : s₀ ≤ s := Nat.cast_le.mp (hc.trans ((not_le.mp ht).le.trans
    (by linarith only [log_le_sub_one_of_pos hp])))
  have hpos := degree_pos (box M S T) (Nat.le_trans (by decide) h.degree)
    (Nat.lt_of_lt_of_le (by decide) hs)
  exact (hb.not_ge (le_trans (sub_le_sub_left
    (log_le_log hpos (hh S T hs₀)) _) hz)).elim

lemma allowance_sqrt {a : ℝ} (ha : 0 < a) (hs : 0 < log (s:ℝ)) :
    allowance s m (a*√(log (s:ℝ))) =
      (10^6 * m * height m / a^2) * log (s:ℝ) := by
  unfold allowance height
  rw [div_pow,mul_pow,sq_sqrt hs.le]
  field_simp

lemma allowance_linear {t : ℝ} (ht : 0 < t) (hs : 0 < log (s:ℝ)) :
    allowance s m (t * log (s:ℝ)) = 10^6 * m * height m / t^2 := by
  unfold allowance height
  field_simp

lemma height_le_double (hr : 2 ≤ R) : height R ≤ 2 * log (R:ℝ) := by
  have hh : (2:ℝ) ≤ R := by exact_mod_cast hr
  have hp : 0 < (R:ℝ) := by linarith only [hh]
  rw [height,log_mul (by norm_num) hp.ne']
  linarith only [log_le_log (by norm_num) hh]

lemma power_absorb {u : ℝ} (hu : 0 ≤ u) : u^2 ≤ exp (4*√u) := by
  have ht : √u ≤ exp √u := by linarith only [add_one_le_exp √u]
  have hh := pow_le_pow_left₀ (sqrt_nonneg u) ht 4
  rw [← exp_nat_mul,show (4:ℕ) = 2*2 from rfl,pow_mul,sq_sqrt hu] at hh
  norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hh
  exact hh.trans_eq (congrArg exp (by ring))

end LogRank.Powers
