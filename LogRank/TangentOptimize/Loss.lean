module
public import LogRank.TangentOptimize.Spec

/-! Separating the nonlinear coefficient from moderate multipliers of the precision errors. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


def mainLoss (H A B t : ℝ) := (2*H^3+H^4)*B*A*t

def noiseLoss (H R A B r β ε ζ : ℝ) :=
  B * ((2*H^3+H^4)*A + H^2*R^3 + R^3) * ε +
    B * (2*H^2*R^3) * r * β + 4*H*A*r*ζ

def sumErrors (H R A B r β t ε ζ : ℝ) :=
  2*H*(t*A*(H^2*B) + ζ*(2*r*A)) + H^2*B*(A*(H^2*t)) +
  H^2*B*(r*(2*R^3*β)) + H^2*B*(R^3*ε) + B*(R^3*ε)

lemma sumErrors_eq (H R A B r β t ε ζ : ℝ) :
    sumErrors H R A B r β (t+ε) ε ζ = mainLoss H A B t + noiseLoss H R A B r β ε ζ := by
  unfold sumErrors mainLoss noiseLoss
  ring

variable {H R A B r β t ε ζ : ℝ}

lemma main_le (hh : 1 ≤ H) (ha : 1 ≤ A) (hb : 1 ≤ B) (ht : 0 ≤ t) :
    mainLoss H A B t ≤ 1000*(H+1)^6*(B+1)^2*A*t := by
  have h1 : H^3 ≤ (H+1)^6 := (pow_le_pow_left₀ (by linarith)
    (by linarith : H ≤ H+1) _).trans (pow_le_pow_right₀ (by linarith) (by decide))
  have h2 : H^4 ≤ (H+1)^6 := (pow_le_pow_left₀ (by linarith)
    (by linarith : H ≤ H+1) _).trans (pow_le_pow_right₀ (by linarith) (by decide))
  unfold mainLoss
  gcongr
  · linarith only [h1,h2,show 0 ≤ (H+1)^6 by positivity]
  · nlinarith

lemma noise_le (hh : 1 ≤ H) (hr : 100 ≤ R) (hh' : H ≤ R) (ha : 1 ≤ A) (ha' : A ≤ R)
    (hb : 1 ≤ B) (hr' : 0 ≤ r) (hβ : 0 ≤ β) (he : 0 ≤ ε) (hz : 0 ≤ ζ) :
    noiseLoss H R A B r β ε ζ ≤ R^10*(B+1)^2*(1+r)*(β+ε+ζ) := by
  have hR : 1 ≤ R := by linarith
  have h1 : (2*H^3+H^4)*A + H^2*R^3 + R^3 ≤ R^10 := by
    calc
      _ ≤ (2*R^3+R^4)*R + R^2*R^3+R^3 := by gcongr
      _ ≤ 5*R^5 := by linarith only [pow_le_pow_right₀ hR (by decide : 4 ≤ 5),
        pow_le_pow_right₀ hR (by decide : 3 ≤ 5)]
      _ ≤ R^10 := by
        rw [show R^10 = R^5*R^5 by ring]
        exact mul_le_mul_of_nonneg_right
          (le_trans (by linarith) (le_self_pow₀ hR (by decide))) (by positivity)
  have h2 : 2*H^2*R^3 ≤ R^10 := by
    calc
      _ ≤ R*R^2*R^3 := by gcongr; linarith
      _ = R^6 := by ring
      _ ≤ _ := pow_le_pow_right₀ hR (by decide)
  have h3 : 4*H*A ≤ R^10 := by
    calc
      _ ≤ R*R*R := by gcongr; linarith
      _ = R^3 := by ring
      _ ≤ _ := pow_le_pow_right₀ hR (by decide)
  have h4 : B ≤ (B+1)^2 := by nlinarith
  have h5 : 1 ≤ (B+1)^2 := by linarith
  calc
    _ ≤ (B+1)^2 * R^10 * ε + (B+1)^2 * R^10 * r * β + R^10*r*ζ := by
      unfold noiseLoss
      gcongr
    _ ≤ (B+1)^2 * R^10 * (1+r) * ε + (B+1)^2 * R^10 * (1+r) * β +
        (B+1)^2 * R^10 * (1+r) * ζ := by
      have e₁ : (B+1)^2*R^10 ≤ (B+1)^2*R^10*(1+r) :=
        le_mul_of_one_le_right (by positivity) (by linarith)
      have e₂ : R^10 ≤ (B+1)^2*R^10 := le_mul_of_one_le_left (by positivity) h5
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right e₁ he)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hβ))
        (mul_le_mul_of_nonneg_right (mul_le_mul e₂ (by linarith) hr' (by positivity)) hz)
    _ = _ := by ring

lemma loss_bound {b m e D C : ℝ} (hh : 1 ≤ H) (hr : 100 ≤ R) (hh' : H ≤ R)
    (ha : 1 ≤ A) (ha' : A ≤ R) (hb : 1 ≤ B) (hm : 0 ≤ m)
    (hβ : 0 ≤ β) (he : 0 ≤ ε) (hz : 0 ≤ ζ) :
    sumErrors H R A B (raw b m) β (error C D e b m ε) ε ζ ≤
      loss H R A B β b m (growth C D e) ε ζ := by
  rw [error,sumErrors_eq]
  have h1 := main_le hh ha hb
    (by unfold growth; positivity : 0 ≤ growth C D e*b^2*m^(-0.225:ℝ))
  have h2 := noise_le hh hr hh' ha ha' hb (by unfold raw; positivity : 0 ≤ raw b m) hβ he hz
  refine (add_le_add h1 h2).trans_eq ?_
  unfold loss
  ring

lemma loss_identity {g j p x c d : ℝ}
    (hh : 1 ≤ H)
    (h : H^2*g = H^2*(j-p)-x-c-H^2*d)
    (hj : |j| ≤ 2*H*(t*A*(H^2*B)+ζ*(2*r*A)))
    (hp : |p| ≤ H^2*B*(A*(H^2*t)))
    (hx : |x| ≤ H^2*B*(r*(2*R^3*β)))
    (hc : |c| ≤ H^2*B*(R^3*ε))
    (hd : |d| ≤ B*(R^3*ε)) :
    |g| ≤ sumErrors H R A B r β t ε ζ := by
  have ha : |g| ≤ |j| + |p| + |x| + |c| + |d| := by
    have hz : 0 < H^2 := by positivity
    apply le_of_mul_le_mul_left _ hz
    rw [← abs_of_nonneg hz.le, ← abs_mul,h,abs_of_nonneg hz.le]
    refine (abs_sub _ _).trans ?_
    refine le_trans (add_le_add (abs_sub _ _) le_rfl) ?_
    refine le_trans (add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl) ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hz.le]
    have h₁ := mul_le_mul_of_nonneg_left (abs_sub j p) hz.le
    have h₂ := le_mul_of_one_le_left (abs_nonneg x) (one_le_pow₀ hh (n := 2))
    have h₃ := le_mul_of_one_le_left (abs_nonneg c) (one_le_pow₀ hh (n := 2))
    linarith only [h₁,h₂,h₃]
  exact ha.trans (add_le_add (add_le_add (add_le_add (add_le_add hj hp) hx) hc) hd)

lemma copies_nonneg {b m : ℝ} (hb : 1 ≤ b) (hr : 0 ≤ raw b m) : 0 ≤ m := by
  by_contra! hm
  have hh : 0 < Real.cos ((-0.225:ℝ)*π) :=
    Real.cos_pos_of_mem_Ioo (by constructor <;> linarith [Real.pi_pos])
  rw [raw,Real.rpow_def_of_neg hm,
    show (0.775:ℝ)*π = (-0.225:ℝ)*π+π by ring,Real.cos_add_pi] at hr
  exact (not_lt.mpr hr) (mul_neg_of_pos_of_neg (by positivity)
    (mul_neg_of_pos_of_neg (Real.exp_pos _) (neg_neg_of_pos hh)))

end LogRank.TangentOptimize
