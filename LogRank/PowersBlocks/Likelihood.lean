module
public import LogRank.PowersBlocks.Slices
public import LogRank.PowersBlocks.Geometric

/-! Entropy increments from measured scores of compressed spectra. -/
@[expose] public section
noncomputable section
namespace LogRank.PowersBlocks
open PowersEntropy Entropy Matrix Finset Real
open scoped Classical Matrix

variable {X ι κ α β : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
  [DecidableEq ι] [DecidableEq κ] {R m n N : ℕ} {K U d : ℝ}

open Entropy.Law
namespace Second

def label (U : ℝ) (r : ℕ) {b : ℕ} (j : Bucket b) (x : ℝ) :=
  clip U (log (r*x/height j))

variable (ρ : State (ι × κ))

def meter (U : ℝ) := Compression.test ρ (test ρ) (label U (Fintype.card ι))

def ratio (z : Bin κ × (ι × κ)) := Fintype.card ι * p ρ z / height z.1

lemma cost (hr : 0 < Fintype.card ι) (hb : log (Fintype.card ι:ℝ) ≤ d*U)
    (z : Bin κ × (ι × κ)) (hz : 0 < p ρ z) :
    log (ratio ρ z) ≤ 2*d*U := by
  have hu := height_pos (dimension ρ.marginal) z.1
  have he : ratio ρ z ≤ (Fintype.card ι:ℝ)^2 := by
    rw [ratio,div_le_iff₀ hu,sq,mul_assoc]
    exact mul_le_mul_of_nonneg_left (p_le ρ z) (Nat.cast_nonneg _)
  refine (log_le_log (by unfold ratio; positivity) he).trans ?_
  rw [log_pow,Nat.cast_ofNat]
  linarith only [hb]

lemma mean_ratio (hr : 0 < Fintype.card ι) :
    (p ρ).E (fun z => log (ratio ρ z)) =
      log (Fintype.card ι:ℝ) - (p ρ).H - (p ρ).E (fun z => log (height z.1)) := by
  have h : (p ρ).E (fun z => log (ratio ρ z)) =
      (p ρ).E (fun z => log (Fintype.card ι:ℝ) + log (p ρ z) - log (height z.1)) := by
    refine E_congr _ fun z hz => ?_
    rw [ratio,log_div (by positivity) (height_pos (dimension ρ.marginal) z.1).ne',
      log_mul (by positivity) hz.ne']
  rw [h,E_sub,E_add,E_const,E_log]
  simp only [sub_eq_add_neg]

lemma mean_score (hU : 1000 ≤ U) (hd : 1 ≤ d) (hr : 0 < Fintype.card ι)
    (hb : log (Fintype.card ι:ℝ) ≤ d*U) :
    (p ρ).E (fun z => log (ratio ρ z)) ≤
      32*d*((meter ρ U).law ρ).E score + 1 := by
  rw [meter,Compression.test_law,E_push]
  have hh := (p ρ).E_mono (f := fun z => log (ratio ρ z))
    (g := fun z => 32*d*score (clip U (log (ratio ρ z)))+1)
    (fun z hz => clip_upper hU hd (cost ρ hr hb z hz))
  rw [E_add,E_mul_left,E_const] at hh
  exact hh

theorem increment (hU : 1000 ≤ U) (hd : 1 ≤ d) (hr : 0 < Fintype.card ι)
    (hb : log (Fintype.card ι:ℝ) ≤ d*U) :
    log (Fintype.card ι:ℝ) + ρ.marginal.H - ρ.H ≤
      3 + log (Fintype.card (Bin κ):ℝ) + 32*d*((meter ρ U).law ρ).E score := by
  have hin : (p ρ).H ≤ ρ.H + log (Fintype.card (Bin κ):ℝ) :=
    Compression.entropy ρ (test ρ)
  have hh := mean_score ρ hU hd hr hb
  rw [mean_ratio ρ hr] at hh
  linarith only [hin,hh,entropy_le ρ]

end Second
end LogRank.PowersBlocks
