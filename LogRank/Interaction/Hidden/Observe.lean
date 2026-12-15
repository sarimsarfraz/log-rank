module
public import LogRank.Interaction.Hidden.Reverse

/-!
# Joint observation with a hidden label

Conditionally on the first observation, hide the second label by
adding an independent reference sample. The KL chain rule and the
one-filler contraction give the information loss in the joint channel.
-/

@[expose] public section
noncomputable section
namespace LogRank.Interaction.Hidden
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {Ω G : Type} [Fintype Ω] [Fintype G] [AddCommGroup G]
  (μ : Law Ω) (F : Ω → Law G) (b : Ω → G) (q : Law G)

def extra (y : G) : Law G := (reverse μ F y).push b ⊛ q

def viewed : Law (G × G) := (μ.bind F).joint (extra μ F b q)

lemma E_viewed (f : G × G → ℝ) :
    (viewed μ F b q).E f =
    μ.E (fun w => (F w).E fun y => q.E fun z => f (y, b w + z)) := by
  rw [viewed, E_joint]
  simp_rw [extra, E_conv, E_push]
  exact E_reverse μ F (fun y w => q.E (fun z => f (y, b w + z)))

variable {μ F b q} {r : Law G} {m : ℝ}

lemma extra_AC (hb : μ.push b = q) (y : G) :
    (extra μ F b q y).AC (q ⊛ q) := by
  have ha : ((reverse μ F y).push b).AC q := hb ▸ (reverse_AC μ F y).push b
  have hp := (pair_AC ha (AC.refl q)).push (fun t => t.1 + t.2)
  rwa [pair_sum, pair_sum] at hp

lemma viewed_AC (hb : μ.push b = q) (hr : (μ.bind F).AC r) :
    (viewed μ F b q).AC (r.pair (q ⊛ q)) :=
  joint_AC hr (fun y _ => extra_AC hb y)

lemma KL_extra (hm : 1 ≤ m) (hq : ∀ z, 0 < q z → -log (q z) ≤ m)
    (hb : μ.push b = q) (y : G) :
    36 * m * (extra μ F b q y).KL (q ⊛ q) + (reverse μ F y).KL μ ≤
      36 * m * (reverse μ F y).KL μ := by
  have ha : ((reverse μ F y).push b).AC q := hb ▸ (reverse_AC μ F y).push b
  have hl : ((reverse μ F y).push b).KL q ≤ (reverse μ F y).KL μ := by
    rw [← hb]
    exact KL_push_le (reverse_AC μ F y) b
  unfold extra
  linarith only [contract hm hq ha, mul_le_mul_of_nonneg_left hl
    (show 0 ≤ 36 * m - 1 by linarith)]

/-- The cost of the extra observation is paid from the information
already present in the first observation. -/
theorem KL_viewed (hm : 1 ≤ m) (hq : ∀ z, 0 < q z → -log (q z) ≤ m)
    (hb : μ.push b = q) (hr : (μ.bind F).AC r) :
    36 * m * (viewed μ F b q).KL (r.pair (q ⊛ q)) + info μ F ≤
      36 * m * μ.E (fun w => (F w).KL r) := by
  have he := (μ.bind F).E_mono (fun y _ => KL_extra (F := F) hm hq hb y)
  rw [E_add, E_mul_left, E_mul_left, info_reverse] at he
  rw [viewed, KL_joint hr (fun y _ => extra_AC hb y), KL_chain μ F r]
  unfold info at *
  linarith only [he]

end LogRank.Interaction.Hidden
