module
public import LogRank.ParkSamples.Rigidity

/-! Dimension-free entropy quotients for individual inputs and weighted families. -/
@[expose] public section
noncomputable section
namespace LogRank.Park
open Entropy Entropy.Law Finset Real
open scoped Classical
open Heat Marton

variable {G : Type} [AddCommGroup G] [Fintype G]

@[simp] lemma Family.e_point (p : Law G) : (Family.point p).e = inter p p := by
  change (atom ()).E (fun _ => (atom ()).E (fun _ => inter p p)) = _
  rw [E_const,E_const]

theorem rigidity (hb : ∀ x : G, x+x=0) (p : Law G) {r : ℝ} (hr : 0 < r)
    (hs : ∀ U : AddSubgroup G, hidden p U ≤ r * size U) :
    inter p p * log (1/r) ≤ 149 * log 2 * p.H := by
  have h : (Family.point p).Sparse r := by
    intro U
    change (atom ()).E (fun _ => hidden p U) ≤ _
    rw [E_const]
    exact hs U
  simpa only [Family.h_point,Family.e_point] using
    Family.rigidity hb hr h

namespace Family

variable (F : Family G)

/-- Averaging the entropy increment from adding an independent component. -/
lemma increment (U : AddSubgroup G) :
    (F.quotient U).h - (F.quotient U).e ≤ F.h - F.e := by
  have h : F.h - (F.quotient U).h ≤ F.sums.h - (F.sums.quotient U).h := by
    rw [diff,diff]
    change _ ≤ (F.μ.pair F.μ).E (fun x => hidden (F.P x.1 ⊛ F.P x.2) U)
    rw [E_pair]
    refine F.μ.E_mono fun i _ => ?_
    rw [← F.μ.E_const (hidden (F.P i) U)]
    exact F.μ.E_mono fun j _ => hidden_conv _ _ _
  rw [← sums_quotient,h_sums,h_sums] at h
  linarith only [h]

theorem exponential (hb : ∀ x : G, x+x=0) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : AddSubgroup G, size U ≤ (2:ℝ) ^ (149*(1+ε)/ε) * F.h ∧
      (F.quotient U).h ≤ (1+ε) * ((F.quotient U).h - (F.quotient U).e) ∧
      (F.quotient U).h ≤ (1+ε) * (F.h - F.e) := by
  let a := 149*(1+ε)/ε
  have h₂ : (0:ℝ) < 2 := by norm_num
  have hlog : 0 < log 2 := Real.log_pos (by norm_num)
  have hp : 0 < (2:ℝ)^a := Real.rpow_pos_of_pos h₂ a
  obtain ⟨U,hu,hs⟩ := F.sparse_quotient ((2:ℝ)^a)⁻¹
  have h := rigidity (binary_quotient hb U) (inv_pos.mpr hp) hs
  rw [one_div,inv_inv,Real.log_rpow h₂] at h
  have h' : (F.quotient U).h ≤ (1+ε)*((F.quotient U).h - (F.quotient U).e) := by
    unfold a at h
    rw [div_mul_eq_mul_div,← mul_div_assoc,div_le_iff₀ hε] at h
    apply le_of_mul_le_mul_left _ hlog
    linarith only [h]
  exact ⟨U,(inv_mul_le_iff₀ hp).mp hu,h',h'.trans
    (mul_le_mul_of_nonneg_left (F.increment U) (by positivity))⟩

end Family

/-- Exponential size in the inverse relative error, with no ambient dimension term. -/
theorem exponential (hb : ∀ x : G, x+x=0) (p : Law G) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : AddSubgroup G, size U ≤ (2:ℝ) ^ (149*(1+ε)/ε) * p.H ∧
      (proj U p).H ≤ (1+ε) * ((proj U p ⊛ proj U p).H - (proj U p).H) ∧
      (proj U p).H ≤ (1+ε) * ((p ⊛ p).H - p.H) := by
  obtain ⟨U,hv,h₁,h₂⟩ := (Family.point p).exponential hb hε
  rw [Family.h_point] at hv
  rw [Family.h_point_proj] at h₁
  rw [Family.h_point_proj,Family.h_point] at h₂
  change (proj U p).H ≤ (1+ε) * ((proj U p).H - (Family.point (proj U p)).e) at h₁
  rw [Family.e_point,inter] at h₁ h₂
  exact ⟨U,hv,by linarith only [h₁],by linarith only [h₂]⟩

end LogRank.Park
