module
public import LogRank.IteratedTrace.Root

/-! Improved exponents from iterated trace decompositions. -/
@[expose] public section
noncomputable section
namespace LogRank.IteratedTrace
open Finset Ordered Module
open scoped Classical

variable {X Y Z I : Type} {S A U B R : Finset X} {T Q : Finset Y}
  {a b c d e h k l m n p q r t u : ℕ}

variable {V W : Space X} {f g : X → ℝ} {D : I → Finset X} {F : X → Y → ℝ}
variable {χ : I → X → Bool} {i : I} {M : X → Y → Bool}

open Real

lemma logs_le (N : ℕ) : (logs N : ℝ) ≤ 4 * log (2+(N:ℝ)) := by
  let a := logs N
  have ha : 1 ≤ a := logs_pos _
  have he : (2:ℝ)^a.pred < 2+(N:ℝ) := by
    exact_mod_cast Nat.pow_pred_clog_lt_self 2 (by omega : 1 < 2+N)
  have hh := log_le_log (by positivity) he.le
  rw [log_pow] at hh
  have hu : (a:ℝ) = a.pred + (1:ℝ) := by
    exact_mod_cast (Nat.succ_pred_eq_of_pos ha).symm
  change (a:ℝ) ≤ _
  linarith only [hh,hu,MultiplicativeWalk.log_labels N,mul_le_mul_of_nonneg_left
    MultiplicativeWalk.half_log_two (Nat.cast_nonneg a.pred)]

lemma rate_pos (N : ℕ) : 0 < log (2+(N:ℝ)) :=
  lt_of_lt_of_le (by norm_num) (MultiplicativeWalk.log_labels N)

variable [Fintype X] [Fintype Y] [Fintype I]

omit [Fintype I] in
lemma Ready.total_rank [NeZero k] (hp : Ready D k (signs M) h univ univ V) :
    IteratedTrace.rank M ≤ finrank ℝ V := by
  unfold IteratedTrace.rank
  rw [Matrix.rank_eq_finrank_span_cols]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨y,rfl⟩
  obtain ⟨v,hv,he⟩ := MWBridge.original (hp y (mem_univ _)).fits
  have hh : (Matrix.of (signs M)).col y = v := funext fun x => (he x (mem_univ x)).symm
  exact hh.symm ▸ hv

theorem trace_family [NeZero k] (hp : Ready D k (signs M) h univ univ V)
    (hd : finrank ℝ V ≤ d) (hh : 1 ≤ h) :
    Family M d h (k * (h:ℝ) * log (2+(Fintype.card I:ℝ))) := by
  intro a c hc
  refine ⟨_,dyadic_tradeoff hp hd hh (a := a) hc,?_⟩
  push_cast
  have he := logs_le (Fintype.card I)
  have hg := (rate_pos (Fintype.card I)).le
  rw [show (96:ℝ)*(k*h*log (2+(Fintype.card I:ℝ)))*2^a =
    6*k*h*2^a*(16*log (2+(Fintype.card I:ℝ))) by ring]
  gcongr
  linarith

theorem sign_family (hp : MultiplicativeWalk.Adaptive χ M V h)
    (hd : finrank ℝ V ≤ d) (hh : 1 ≤ h) :
    Family M d h (h * log (2+(Fintype.card I:ℝ))) := by
  intro a c hc
  refine ⟨_,adaptive_tradeoff hp hd hh (a := a) hc,?_⟩
  push_cast
  rw [show (96:ℝ)*(h*log (2+(Fintype.card I:ℝ)))*2^a =
    24*h*2^a*(4*log (2+(Fintype.card I:ℝ))) by ring]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (logs_le _) (by positivity)) _

theorem trace_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
      (D : I → Finset X) (k : ℕ) [NeZero k] (M : X → Y → Bool) (V : Space X) (d h : ℕ),
      1 ≤ d → 1 ≤ h → finrank ℝ V ≤ d → Ready D k (signs M) h univ univ V →
      ∃ n : ℕ, Protocol M n ∧ (n:ℝ) ≤
        C * bound d h (k * (h:ℝ) * log (2+(Fintype.card I:ℝ))) := by
  obtain ⟨C,hC,hc⟩ := cubic
  refine ⟨C+192,by linarith,?_⟩
  intro X Y I _ _ _ D k _ M V d h hd hh hv hp
  have hk := NeZero.pos k
  have hl := rate_pos (Fintype.card I)
  exact optimize hc hC hd (by positivity) (hp.total_rank.trans hv) (trace_family hp hv hh)

theorem adaptive_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
      (χ : I → X → Bool) (M : X → Y → Bool) (V : Space X) (d h : ℕ),
      1 ≤ d → 1 ≤ h → finrank ℝ V ≤ d → MultiplicativeWalk.Adaptive χ M V h →
      ∃ n : ℕ, Protocol M n ∧ (n:ℝ) ≤ C * bound d h (h * log (2+(Fintype.card I:ℝ))) := by
  obtain ⟨C,hC,hc⟩ := cubic
  refine ⟨C+192,by linarith,?_⟩
  intro X Y I _ _ _ χ M V d h hd hh hv hp
  have hl := rate_pos (Fintype.card I)
  exact optimize hc hC hd (by positivity) ((MWBridge.ready hp).total_rank.trans hv)
    (sign_family hp hv hh)

end LogRank.IteratedTrace
