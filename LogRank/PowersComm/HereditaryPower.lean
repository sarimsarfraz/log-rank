module

public import LogRank.PowersComm.Hereditary

/-!
# A hereditary power deficit gives an exponential square-root bound
-/

@[expose] public section
noncomputable section
namespace LogRank.Powers
open Entropy Entropy.Law PowersRank PowersPeel Fractional Matrix Finset Real
open scoped Classical Matrix

variable {X Y : Type} {g : Bool → ℝ} {f : X → Y → Bool}
  {M : Matrix X Y ℝ} {S : Finset X} {T : Finset Y}
  {m R s b : ℕ} {U V L A B C : ℝ}

lemma exp_absorb {c x y : ℝ} (h : x + c ≤ y + 1) : c * exp x ≤ exp y := by
  refine le_trans (b := exp (y-x)*exp x) (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le) ?_
  · linarith only [h,add_one_le_exp (y-x)]
  rw [← exp_add,sub_add_cancel]

lemma hereditary_absorb (hL : 1 ≤ L) (ha : 1 ≤ A) (hc : 1 ≤ C) :
    exp (C+1) + 10^5 * exp (A*√L) * L^2 ≤ exp ((C+A+10^6)*√L) := by
  let y := (C+A+5)*√L
  have hs : 1 ≤ √L := one_le_sqrt.mpr hL
  have h₁ : exp (C+1) ≤ exp y := by
    rw [exp_le_exp]
    exact (show C+1 ≤ C+A+5 by linarith only [ha]).trans
      (le_mul_of_one_le_right (by linarith only [ha,hc]) hs)
  have h₂ : exp (A*√L) * L^2 ≤ exp y := by
    refine (mul_le_mul_of_nonneg_left (power_absorb (by linarith only [hL])) (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp]
    unfold y
    linarith only [mul_le_mul_of_nonneg_right hc (sqrt_nonneg L),sqrt_nonneg L]
  rw [mul_assoc]
  refine (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 10^5))).trans ?_
  rw [← one_add_mul]
  apply exp_absorb
  unfold y
  linarith only [hs]

lemma sqrt_step (hm : 2 ≤ m) {ε : ℝ} (hε : 0 < ε) (ha : 1000 ≤ A)
    (ha' : 128 * height m ≤ A) (ha'' : 10^6 * m * height m / ε < A)
    (hs : 2 ≤ s) (hsR : s ≤ R) (hv : A^2 ≤ log (s:ℝ)) :
    ∃ U, Admissible s m U ∧ exp U ≤ exp (A*√(height R)) ∧
      allowance s m U < m*log (s:ℝ) - log ((s:ℝ)^((m:ℝ)-ε)) := by
  have ha₀ : 0 < A := by linarith only [ha]
  have hl : 16 ≤ log (s:ℝ) := by nlinarith only [ha,hv]
  have hp : 0 < log (s:ℝ) := by linarith only [hl]
  have hd := (le_sqrt ha₀.le hp.le).mpr hv
  have hu : A ≤ A*√(log (s:ℝ)) :=
    le_mul_of_one_le_right ha₀.le (by linarith only [ha,hd])
  refine ⟨A*√(log (s:ℝ)),⟨rank_large hs hl,ha.trans hu,?_,hm,?_⟩,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right hd (sqrt_nonneg _)).trans_eq (mul_self_sqrt hp.le)
  · have h := log_height (show 1 ≤ m by omega)
    linarith only [h,ha',hu]
  · have hs₁ := show 1 ≤ s by omega
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (sqrt_le_sqrt ((log_height hs₁).trans (height_mono hs₁ hsR))) ha₀.le)
  have hδ : 10^6 * m * height m / A^2 < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have ht := (div_lt_iff₀ hε).mp ha''
    have h₁ : A ≤ A^2 := by nlinarith only [ha]
    linarith only [ht,mul_le_mul_of_nonneg_right h₁ hε.le]
  rw [allowance_sqrt ha₀ hp,log_rpow (Nat.cast_pos.mpr (show 0 < s by omega))]
  linarith only [mul_lt_mul_of_pos_right hδ hp]

theorem hereditary_power (red : RankReduction) (hd : Direct) (it : Iterate) :
    HereditaryPower := by
  intro m hm ε hε s₀
  let a := max (10^6 * m * height m / ε + 1) (max 1000 (128*height m))
  let c := s₀ + a^2
  have ha : 1000 ≤ a := le_trans (le_max_left _ _) (le_max_right _ _)
  have ha' : 128*height m ≤ a := le_trans (le_max_right _ _) (le_max_right _ _)
  have ha'' : 10^6 * m * height m / ε < a :=
    lt_of_lt_of_le (by linarith : _ < 10^6 * m * height m / ε + 1) (le_max_left _ _)
  have hc : 1 ≤ c := by unfold c; nlinarith only [ha,Nat.cast_nonneg (α := ℝ) s₀]
  refine ⟨c+a+10^6,by linarith only [hc,ha],?_⟩
  intro X Y _ _ g hi hg f M R hr hh
  have he : 1 ≤ exp (a*√(height R)) := one_le_exp (by positivity)
  obtain ⟨n,hn,hb⟩ := hereditary_run red hd it hi hg hr hh
    (show (s₀:ℝ) ≤ c by unfold c; exact le_add_of_nonneg_right (sq_nonneg _)) he
    (fun _ hs hsR hv => sqrt_step hm hε ha ha' ha'' hs hsR
      (by unfold c at hv; linarith only [hv,Nat.cast_nonneg (α := ℝ) s₀]))
  exact ⟨n,hn,hb.trans (hereditary_absorb (height_one hr) (by linarith only [ha]) hc)⟩

end LogRank.Powers
