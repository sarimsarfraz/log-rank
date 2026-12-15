module

public import LogRank.ScaleAffine.Statement
public import LogRank.ScaleAffine.Step

/-!
# Affine replacement for all allowed word tests
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAffine
open MvPolynomial Finset Matrix ScaleFock Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleTransfer ScaleModel
open scoped Classical Matrix

open Function

namespace Setup

variable {D X V W Z : Type} [Fintype X] [Fintype V] [Fintype W] [Fintype Z]
  (s : Setup D X V W Z) {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]
  {A : Matrix (J → Z) (I → Z) ℝ} {f : I → Role D V} {g : J → Role D V}

lemma initial (ha : Allowed s.guard s.m A f g) (hf : ∀ i, f i ≠ .F)
    (hg : ∀ j, g j ≠ .F) (n : ℕ) :
    |observed s.ν s.H A f g - s.N.mixed s.P s.b A f g| ≤ s.err n := by
  rw [s.N.mixed_initial _ _ _ _ _ hf hg]
  refine (s.init ha.len f g ha.validL ha.validR hf hg A ha.small ha.labels).trans ?_
  linarith only [s.err_ge n,s.he,s.hw]

lemma controls (n : ℕ) : s.Controls n := by
  induction n with
  | zero =>
    intro I J _ _ _ _ A f g ha hn
    refine s.initial ha ?_ ?_ 0
    · intro i hi
      have hp := tally_pos (show high (f i) from hi)
      omega
    intro j hj
    have hp := tally_pos (show high (g j) from hj)
    omega
  | succ n ih =>
    intro I J _ _ _ _ A f g ha hn
    by_cases hf : ∃ i, f i = .F
    · obtain ⟨_,hi⟩ := hf
      exact s.lower ih ha hn hi
    by_cases hg : ∃ j, g j = .F
    · obtain ⟨_,hj⟩ := hg
      rw [← observed_transpose,← s.N.mixed_flip]
      exact s.lower ih ha.flip ((Nat.add_comm _ _).trans_le hn) hj
    push Not at hf hg
    exact s.initial ha hf hg (n+1)

theorem finish : comparison s.guard s.ν s.H (gaussian s.P s.N.pos s.b) s.m .G
    (wordLoss s.m s.B * (s.δ+s.ε+s.ω)) := by
  intro I J _ _ _ _ hm f g hf hg hf' hg' A hs ho
  have h : Allowed s.guard s.m A f g := ⟨hm,hf,hg,hs,ho⟩
  rw [← s.N.mixed_final _ _ _ _ _ hf' hg']
  exact (s.controls s.m h ((Nat.add_le_add (tally_le _ f) (tally_le _ g)).trans hm)).trans
    (budget_total _ s.bound.size s.hd s.he s.hw)

end Setup

/-- Extend the old model by independent Gaussian coordinates. Uniform control
of the real Stein error and all terminal words implies the affine comparison. -/
theorem affine : Affine := by
  intro D V W X Z _ _ _ _ guard μ ν H P r w Γ b B δ ε ω m _ hB hb hb' hd he hw hw'
    hr hfit hF hG hOld hL hΓ _ hp ht hs hc
  let N : Noise X V := ⟨μ,r,w,Γ,hΓ,hp⟩
  let s : Setup D X V W Z :=
    ⟨N,guard,ν,H,P,m,B,b,δ,ε,ω,hb,hb',hd,he,hw,hw',hr,hfit,
      ⟨hB,hF,hG,hOld,hL⟩,ht,hs,hc⟩
  exact @Setup.finish D X V W Z _ _ _ _ s

#print axioms affine

end LogRank.ScaleAffine
