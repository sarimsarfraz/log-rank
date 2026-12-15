module
public import LogRank.ScaleBalance.Minimum

/-! An exact first variation from the affine majorant on the positive face. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleBalance
open ScaleNuclear Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open Entropy.Law PowersRegular

variable {X Y V W : Type} [Fintype X] [Fintype Y] [Fintype V] [Fintype W]
  {p p₀ ρ : Law X} {q q₀ : Law Y} {M : Matrix X Y ℝ}
  {K L R b : ℝ} {s : X → V → ℝ} {t : Y → V → ℝ}

/-- Tilting the current law works even if the minimizer is on a proper face. -/
theorem entropy_tangent (p p₀ : Law X) (g : X → ℝ)
    (h : ∀ ρ : Law X, ρ.AC p → p.KL p₀ + p.E g ≤ ρ.KL p₀ + ρ.E g) :
    (∀ x, 0 < p x → log (p x) - log (p₀ x) + g x = p.KL p₀ + p.E g) ∧
    (∀ ρ : Law X, ρ.AC p → ρ.KL p + (p.KL p₀ + p.E g) = ρ.KL p₀ + ρ.E g) := by
  let f := fun x => log (p₀ x) - log (p x) - g x
  have he (ρ : Law X) (hρ : ρ.AC p) :
      ρ.KL (tilt p f) = ρ.KL p₀ + ρ.E g + log (Z p f) := by
    rw [KL_tilt _ _ hρ,KL,KL,← E_sub,← E_add]
    congr 1
    exact ρ.E_congr fun x _ => by dsimp only [f]; ring
  have hz : (tilt p f).KL (tilt p f) = 0 := by simp only [KL,sub_self,E_const]
  have hg := he (tilt p f) (tilt_AC p f)
  have hp : p = tilt p f := eq_of_KL_nonpos (AC_tilt p f)
    (by linarith only [hz,hg,h (tilt p f) (tilt_AC p f),he p (AC.refl _)])
  have hs : p.KL p₀ + p.E g + log (Z p f) = 0 := by
    rw [← he p (AC.refl p),← hp]
    simp only [KL,sub_self,E_const]
  constructor
  · intro x hx
    have hh := log_tilt p f x hx
    rw [← hp] at hh
    dsimp only [f] at hh
    linarith only [hs,hh]
  · intro ρ hρ
    have hh := he ρ hρ
    rw [← hp] at hh
    linarith only [hs,hh]

lemma Optimal.compare (h : Optimal M K p₀ p q₀ q) (hm : ∀ x y, (M x y)^2 = 1)
    (hk : 0 ≤ K) (hr : Represents M p q (cost M p q) s t) (hρ : ρ.AC p) :
    K * (1 - nuclear (sample ρ s * (sample q t)ᵀ)) ≤ ρ.KL p₀ - p.KL p₀ := by
  have hc := h.minimize ρ q (hρ.trans h.row) h.col
  have hl : 0 < cost M p q := lt_of_lt_of_le zero_lt_one (cost_bounds hm p q).1
  have hd := (hr.ac hρ (AC.refl _)).formula hl.le
  have ht : 0 < nuclear (sample ρ s * (sample q t)ᵀ) :=
    pos_of_mul_pos_right (by rw [← hd]; exact lt_of_lt_of_le zero_lt_one (cost_bounds hm ρ q).1) hl.le
  rw [hd,log_mul hl.ne' ht.ne'] at hc
  linarith only [hc,mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos ht) hk]

structure Variation (p₀ p : Law X) (K : ℝ) (s : X → V → ℝ)
    (q : Law Y) (t : Y → V → ℝ) : Prop where
  score : ∀ x, 0 < p x →
    log (p x) - log (p₀ x) + K/2 * vnorm (s x)^2 = p.KL p₀ + K/2
  deviation : ∀ ρ : Law X, ρ.AC p →
    K * (hs2 (sample ρ s) + 1 - 2 * nuclear (sample ρ s * (sample q t)ᵀ)) ≤
      2 * ρ.KL p

/-- A global upper bound on the fidelity suffices, with equality at the minimum.
In particular no differentiation of eigenvalues at a multiple root is needed. -/
theorem Optimal.variation (h : Optimal M K p₀ p q₀ q) (hm : ∀ x y, (M x y)^2 = 1)
    (hk : 0 ≤ K) (hr : Represents M p q (cost M p q) s t)
    (hs : hs2 (sample p s) = 1) (ht : hs2 (sample q t) = 1) :
    Variation p₀ p K s q t := by
  let g := fun x => K/2 * vnorm (s x)^2
  have hg (ρ : Law X) : ρ.E g = K/2 * hs2 (sample ρ s) := by
    rw [sample_sq,← E_mul_left]
  have hg' : p.E g = K/2 := by rw [hg,hs,mul_one]
  have hmin (ρ : Law X) (hρ : ρ.AC p) : p.KL p₀ + p.E g ≤ ρ.KL p₀ + ρ.E g := by
    have hb := tangent (sample ρ s) (sample q t)
    rw [ht] at hb
    rw [hg',hg]
    linarith only [h.compare hm hk hr hρ,mul_le_mul_of_nonneg_left hb hk]
  obtain ⟨h₁,h₂⟩ := entropy_tangent p p₀ g hmin
  rw [hg'] at h₁
  refine ⟨h₁,fun ρ hρ => ?_⟩
  have hh := h₂ ρ hρ
  rw [hg',hg] at hh
  linarith only [hh,h.compare hm hk hr hρ]

end LogRank.ScaleBalance
