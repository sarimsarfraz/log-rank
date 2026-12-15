module
public import LogRank.Interaction.Hidden.Observe

/-!
# The replacement identity with additive noise

With first observation Y + noise and second observation b + filler,
their difference is x + noise − a − filler. This equality lets us keep
only a law on the group in the iteration, instead of keeping an entire
history of observations.
-/

@[expose] public section
noncomputable section
namespace LogRank.Interaction.Hidden
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {Ω G : Type} [Fintype Ω] [Fintype G] [AddCommGroup G]
  {p q r ν : Law G} {μ : Law Ω} {X Y a b : Ω → G} {x : G} {m : ℝ}

/-- The common replacement noise. -/
def advance (p q ν : Law G) : Law G := ν ⊛ ((p ⊛ q).push Neg.neg)

omit [AddCommGroup G] in
lemma surprise_entropy (hp : ∀ z, 0 < p z → -log (p z) ≤ m) : p.H ≤ m := by
  rw [H, ← E_neg]
  exact p.E_le_of_forall_le hp

lemma advance_entropy (hp : ∀ z, 0 < p z → -log (p z) ≤ m)
    (hq : ∀ z, 0 < q z → -log (q z) ≤ m) (ν : Law G) :
    (advance p q ν).H ≤ ν.H + 2 * m := by
  refine (ν.H_conv_le _).trans (add_le_add le_rfl ?_)
  rw [two_mul]
  exact ((p ⊛ q).H_push_le _).trans ((p.H_conv_le q).trans
    (add_le_add (surprise_entropy hp) (surprise_entropy hq)))

def channel (ν : Law G) (Y : Ω → G) (w : Ω) : Law G := ν.shift (Y w)

lemma bind_channel (μ : Law Ω) (X : Ω → G) (ν : Law G) :
    μ.bind (channel ν X) = μ.push X ⊛ ν := by
  apply ext_E
  intro f
  rw [E_bind, E_conv, E_push]
  refine μ.E_congr fun w _ => ?_
  rw [channel, E_shift]
  exact ν.E_congr fun z _ => congrArg f (add_comm _ _)

lemma Move.replace (h : Move p q x μ Y a b) (ν : Law G) :
    (viewed μ (channel ν Y) b q).push (fun t => t.1 - t.2) =
      (advance p q ν).shift x := by
  apply ext_E
  intro f
  rw [E_push, E_viewed, E_shift, advance, E_conv, ← h.left]
  simp_rw [channel, E_shift, E_push, E_conv, E_push]
  rw [ν.E_comm μ (fun z w => q.E (fun y => f (z + -(a w + y) + x)))]
  refine μ.E_congr fun w hw => ν.E_congr fun z _ => q.E_congr fun v _ => congrArg f ?_
  have he := h.step w hw
  rw [show Y w = b w - a w + x by rw [← he, sub_add_cancel]]
  abel

/-- A comparison law independent of the starting state. -/
def reference (r q : Law G) : Law G := (r.pair (q ⊛ q)).push (fun t => t.1 - t.2)

lemma Move.AC (h : Move p q x μ Y a b) (hr : (μ.bind (channel ν Y)).AC r) :
    ((advance p q ν).shift x).AC (reference r q) := by
  rw [← h.replace ν]
  exact (viewed_AC h.right hr).push _

lemma Move.drop (h : Move p q x μ Y a b) (hm : 1 ≤ m)
    (hq : ∀ z, 0 < q z → -log (q z) ≤ m) (hr : (μ.bind (channel ν Y)).AC r) :
    36 * m * ((advance p q ν).shift x).KL (reference r q) + info μ (channel ν Y) ≤
    36 * m * μ.E (fun w => (ν.shift (Y w)).KL r) := by
  refine le_trans ?_ (KL_viewed hm hq h.right hr)
  rw [← h.replace ν]
  exact add_le_add (mul_le_mul_of_nonneg_left (KL_push_le (viewed_AC h.right hr) _)
    (by linarith)) le_rfl

def potential (ρ ν : Law G) : ℝ := (ρ ⊛ ν).H - ν.H

lemma potential_nonneg (ρ ν : Law G) : 0 ≤ potential ρ ν :=
  sub_nonneg.mpr (ρ.H_conv_ge _)

lemma potential_le (ρ ν : Law G) : potential ρ ν ≤ ρ.H :=
  sub_le_iff_le_add.mpr (ρ.H_conv_le _)

lemma potential_eq (μ : Law Ω) (X : Ω → G) (ν : Law G) :
    potential (μ.push X) ν = info μ (channel ν X) := by
  have he (w : Ω) : (channel ν X w).E (fun z => log (channel ν X w z)) = -ν.H := by
    rw [channel, E_shift]
    simpa only [shift_apply, add_sub_cancel_right] using ν.E_log
  rw [potential, ← bind_channel, H, E_bind, info]
  simp only [KL, E_sub, he, E_const]
  ring

end LogRank.Interaction.Hidden
