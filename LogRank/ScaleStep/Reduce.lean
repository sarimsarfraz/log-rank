module
public import LogRank.ScaleStep.Correction

/-! The shared truncation estimate and its first use after correcting the top grade. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleStep
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleTransfer ScaleCuts ScaleNumbers

variable {b : Step} {s : Stage} {G X V F H U R B P S d e t z a x y u v : ℝ}
  {n m p q : ℕ}

namespace Frame
variable (h : Frame b G X V F H)
include h

lemma reduce (hd : 1 ≤ d) (hw : Scaled d (40*X) b.d)
    (hp : 1 ≤ P) (hc : Major P X) (hs : 1 ≤ S) (hu : Major S u)
    (hu₀ : 0 ≤ u) (hu' : u ≤ 3*V+100*X) (hr : exp (2+u*raise b.n) ≤ R) :
    Compress (b.p+b.q) b.p d b.z P S R h.work.τ (b.s.K^(4*base)) := by
  have hw' := (h.dimension_shift hw).mono (show 3*H ≤ 100*H by linarith only [h.reserves.large])
  have hh := h.compress_dim (zero_le_one.trans hd) hw'
  have hi : Major (((b.p+b.q:ℕ)+1:ℝ)/h.work.τ) H := by
    refine ((major_succ (b.p+b.q)).div (major_inv_exp_neg G)).mono ?_
    push_cast
    linarith only [q_size b,h.low,h.xh,h.amplification,h.large]
  have ha : ((b.p+b.q:ℕ):ℝ) ≤ H := (Nat.cast_le.mpr (triple b)).trans h.sg
  have hx := (h.raw_power (triple b) hc (hu.mono hu')).mono
    (show F/20 ≤ H by linarith only [h.fh,h.fpos])
  intro X' Z _ _ μ f e hz hf
  exact shrink h.reserves (by have := b.hn; omega : 1 ≤ b.n) (by omega : 1 ≤ b.n+1)
    (degree b) (Nat.le_add_right _ _) ha (zero_le_one.trans (z_bound b)) le_rfl hd
    hh.1 hh.2 hp hs hx hu hu₀ hr h.tau h.tau_le hi hz hf

lemma pre_low : Scaled (b.d+h.work.d₀) (15*X+1) b.d := by
  have hd := zero_le_one.trans (d_bound b)
  exact ((Scaled.trivial hd).mono (show 0 ≤ 15*X by linarith only [h.xpos])).add
    (Scaled.exact_mul _ hd)

lemma pre_cap : Scaled (b.midCap h.work.P₀) (G+5*G) b.start.P :=
  (h.mid (zero_le_one.trans h.P₀)).trans
    (Scaled.exact_mul (5*G) (zero_le_one.trans b.start.hP))

lemma initial_cap : 1 ≤ b.midCap h.work.P₀ := by
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by simp) (by simp))
    (one_le_mul_of_one_le_of_one_le (bound_one b) h.P₀)

theorem first_compression :
    Compress (b.p+b.q) b.p (b.d+h.work.d₀) b.z (b.midCap h.work.P₀)
      (b.start.P*h.work.S₀*2) h.work.S₁ h.work.τ (b.s.K^(4*base)) := by
  have h₁ := h.amplification
  have h₂ := h.large
  have hd : 1 ≤ b.d+h.work.d₀ := by linarith only [d_bound b,h.d₀]
  have hw := h.pre_low.mono (show 15*X+1 ≤ 40*X by linarith)
  have hc := (h.pre_cap.major (zero_le_one.trans h.initial_cap) h.coeff).mono
    (show G+5*G+X/2 ≤ X by linarith)
  have hs : 1 ≤ b.start.P*h.work.S₀*2 := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le b.start.hP (b.start.hS.trans h.S₀)) one_le_two
  have hu : Major (b.start.P*h.work.S₀*2) (V+20*X) :=
    ((h.coeff.mul ((Major.exp_self (15*X)).mul h.slope)).mul Major.two).mono (by linarith)
  intro Y Z _ _ μ f e hz hf
  exact h.reduce hd hw h.initial_cap hc hs hu (by linarith only [h.vnn,h.xpos])
    (by linarith only [h.vnn,h.xpos]) le_rfl hz hf

end Frame

end LogRank.ScaleStep
