module
public import LogRank.ScaleCuts.Operator

/-! A uniform precision reduction for one pencil and for iterated tests. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleCuts
open ScaleTransfer Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleTransfer.Coord
open ScaleModel (Op)

variable {X U V Z W I J : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype Z]
  [Fintype W] [Fintype I] [Fintype J] {A : Matrix Z (U × V) ℝ}
  {u : U → ℝ} {v : V → ℝ} {C D K R a p b ε M : ℝ} {L : ℕ}

variable {B : ℝ} {q : ℕ}

def loss (q : ℕ) (M : ℝ) := 2*((q:ℝ)+1)*M^(q+1)

def liftDegree (C : ℝ) := ⌈C⌉₊ + 4

lemma loss_ge (q : ℕ) (h : 1 ≤ M) : 1 ≤ loss q M :=
  one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) q]) (one_le_pow₀ h)

lemma lift_ge (h : 4 ≤ B) (C : ℝ) : C ≤ B^⌈C⌉₊ := by
  let m := ⌈C⌉₊
  have h' : (m:ℝ) ≤ (2:ℝ)^m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
  exact (Nat.le_ceil C).trans (h'.trans (pow_le_pow_left₀ (by norm_num) (by linarith) _))

lemma loss_log (C : ℝ) (hD : 1 ≤ D) (ha : 0 < a)
    (hb : 4 ≤ B) (hd : D+1 ≤ B) (hi : 1/a ≤ B) (hq : (q:ℝ)+1 ≤ B) :
    B + log (loss q (multiplier C D a)) ≤ B^(liftDegree C) := by
  let m := ⌈C⌉₊
  have hb₀ : 0 ≤ B := by linarith
  have hd' : 0 ≤ D+1 := by linarith
  have h₁ : ((q:ℝ)+1)*(C*(D+1)/a) ≤ B^m * B^3 := by
    calc
      _ = C * ((q+1:ℝ) * (D+1) * (1/a)) := by ring
      _ ≤ B^m * (B * B * B) := by
        have hc := lift_ge hb C
        gcongr
      _ = _ := by ring
  have h₂ : log (2*(q+1:ℝ)) ≤ 2*B := by
    linarith only [log_le_sub_one_of_pos (by positivity : 0 < 2*(q+1:ℝ)),hq]
  have h₃ : B ≤ B^m * B^3 :=
    (le_self_pow₀ (by linarith) (by decide : 3 ≠ (0:ℕ))).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith)))
  have h₄ := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ B^m * B^3)
  rw [loss,multiplier,log_mul (by positivity) (by positivity),log_pow,log_exp,Nat.cast_succ]
  change _ ≤ B^(m+4)
  rw [pow_add]
  linarith only [h₁,h₂,h₃,h₄]

lemma raise_precision (hC : 0 ≤ C) (hD : 1 ≤ D) (ha : 0 < a)
    (hb : 4 ≤ B) (hd : D+1 ≤ B) (hi : 1/a ≤ B) (hq : (q:ℝ)+1 ≤ B)
    (hR : 4 ≤ R) (hε : 0 < ε) (hε' : ε ≤ 1)
    (ht : 2+D+1/a+log (2*R/ε) ≤ B)
    {L' : ℕ} (hl : liftDegree C * L ≤ L') (hL : B^L' ≤ log K) :
    (2+D+1/a+log (2*R/(ε/loss q (multiplier C D a))))^L ≤ log K := by
  let F := loss q (multiplier C D a)
  have hf : 1 ≤ F := loss_ge _ (multiplier_ge hC hD ha)
  have hf' : 0 < F := by linarith
  have hr : 0 < R := by linarith
  have h₁ := loss_log C hD ha hb hd hi hq
  have h₂ : 0 ≤ log (2*R/ε) := log_nonneg ((le_div_iff₀ hε).mpr (by linarith))
  rw [show 2*R/(ε/loss q (multiplier C D a)) = 2*R/ε * F from
    (by change 2*R/(ε/F) = _; field_simp),log_mul (by positivity) hf'.ne']
  refine le_trans (pow_le_pow_left₀ ?_ (show 2+D+1/a+(log (2*R/ε)+log F) ≤
    B^liftDegree C from ?_) L) ?_
  · linarith [one_div_pos.mpr ha,log_nonneg hf]
  · change B + log F ≤ _ at h₁
    linarith only [h₁,ht]
  rw [← pow_mul]
  exact (pow_le_pow_right₀ (by linarith) hl).trans hL

end LogRank.ScaleCuts
