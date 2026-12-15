module
public import LogRank.ScaleModel.Atoms

/-! A common finite descent for the correction fit and the Gaussian residual fit. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel.Dictionary
open Entropy CubeJets SongZhang SongZhang.Gram Finset Real
open scoped Classical Matrix

variable {X V : Type} [Fintype X] [Fintype V] {μ ν : Law X} {D c L θ U ε d : ℝ}
  {S : Dictionary X V D} {k n : ℕ} {a f y : X → V → ℝ}

def Cap (μ : Law X) (f y : X → V → ℝ) (U : ℝ) : Prop :=
  ∀ x, 0 < μ x → (f x - y x) ⬝ᵥ (f x - y x) ≤ U

lemma Cap.shift (h : Cap μ f y U) (g : Shift μ ν c) : Cap ν f y U :=
  fun x hx => h x (g.support hx)

lemma Cap.nonneg (h : Cap μ f y U) : 0 ≤ U := by
  obtain ⟨x, hx⟩ := μ.exists_pos
  exact (dot_nn _).trans (h x hx)

lemma Cap.bdd (h : Cap μ f y U) (hD : 0 ≤ D) (hu : U ≤ D^2) : Bdd μ (f-y) D :=
  fun x hx => (vnorm_iff hD).mpr ((h x hx).trans hu)

lemma Cap.approx (h : Cap μ f y U) (hf : Bdd μ f D) (hD : 0 ≤ D)
    (hu : U ≤ D^2) : Bdd μ y (2*D) := by
  have g := hf.sub (h.bdd hD hu)
  rwa [sub_sub_cancel, ← two_mul] at g

private lemma decrease {z : X → V → ℝ} {R : ℝ}
    (h : Cap μ f y U) (hz : Bdd μ z R) (ht : 0 ≤ θ) (hr : θ * R^2 ≤ ε)
    (hgap : ε ≤ μ.E (fun x => (f x - y x) ⬝ᵥ z x)) :
    -U + θ*ε ≤ μ.E (fun x =>
      -((f x - (y + θ • z) x) ⬝ᵥ (f x - (y + θ • z) x))) := by
  have hg := mul_le_mul_of_nonneg_left hgap (show 0 ≤ 2*θ by positivity)
  calc
    _ ≤ -(U + θ^2*R^2) + 2*θ * μ.E (fun x => (f x - y x) ⬝ᵥ z x) := by
      linarith only [hg, mul_le_mul_of_nonneg_left hr ht]
    _ ≤ _ := by
      rw [← Law.E_mul_left, ← μ.E_const (-(U + θ^2*R^2)), ← Law.E_add]
      refine μ.E_mono fun x hx => ?_
      rw [Pi.add_apply, Pi.smul_apply, ← sub_sub, dot_sub_sq, dot_scale, dotProduct_smul,
        smul_eq_mul]
      have hq : z x ⬝ᵥ z x ≤ R^2 := by
        rw [← vnorm_sq]
        exact pow_le_pow_left₀ (vnorm_nn _) (hz x hx) _
      linarith only [h x hx, mul_le_mul_of_nonneg_left hq (sq_nonneg θ)]

private lemma improve (hD : 0 < D) (hL : 0 ≤ L)
    (ht : 0 ≤ θ) (hr : θ * (L*D + 2*D)^2 ≤ ε)
    (hd : 0 < d) (hd' : 2*d ≤ θ*ε) (hf : Bdd μ f D) (hy : Cap μ f y U)
    (hu : U ≤ D^2) (ha : S.atom μ a)
    (hgap : ε ≤ μ.E (fun x => (f x - y x) ⬝ᵥ (L • a x - y x))) :
    ∃ ν : Law X, Shift μ ν (log (D^2 / d)) ∧
      Cap ν f (y + θ • (L • a - y)) (U - d) := by
  let z := L • a - y
  let y' := y + θ • z
  have hz : Bdd μ z (L*D + 2*D) := by
    have hz := ((S.bound ha).smul L).sub (hy.approx hf hD.le hu)
    rwa [abs_of_nonneg hL] at hz
  have hg := decrease hy hz ht hr hgap
  have hU : -(U-d)+d ≤ -U+θ*ε := by linarith only [hd']
  have hm (x : X) (_ : 0 < μ x) :
      -((f x - y' x) ⬝ᵥ (f x - y' x)) ≤ -(U-d) + D^2 := by
    linarith only [dot_nn (f x - y' x), hd, hu]
  obtain ⟨ν, hn, hc⟩ := Shift.of_gap μ _ hd (sq_pos_of_pos hD) (hU.trans hg) hm
  exact ⟨ν, hn, fun x hx => neg_le_neg_iff.mp (hc x hx)⟩


/-- Finite Frank–Wolfe descent. The mixture count and log likelihood bound are
both explicit. All inequalities also hold when the new law has a smaller support. -/
theorem fit_aux (S : Dictionary X V D) (hD : 0 < D) (hL : 0 ≤ L)
    (ht : 0 ≤ θ) (ht' : θ ≤ 1) (hr : θ * (L*D + 2*D)^2 ≤ ε)
    (hd : 0 < d) (hd' : 2*d ≤ θ*ε) (hdD : d ≤ D^2)
    (hn : D^2 < (n:ℝ)*d) (hc : 0 ≤ c) (hf : Bdd μ f D) :
    ∃ (ν : Law X) (y : X → V → ℝ),
      Shift μ ν (n * (c + log (D^2/d))) ∧ S.Mix ν L n y ∧ Bdd ν (f-y) D ∧
        S.Stationary ν L c ε f y := by
  have hcost : 0 ≤ c + log (D^2/d) :=
    add_nonneg hc (log_nonneg ((one_le_div hd).mpr hdD))
  by_contra hno
  have step (k : ℕ) (hk : k ≤ n) :
      ∃ (ν : Law X) (y : X → V → ℝ), Shift μ ν (k * (c + log (D^2/d))) ∧
        S.Mix ν L k y ∧ Cap ν f y (D^2 - k*d) := by
    induction k with
    | zero =>
      refine ⟨μ, 0, by simpa using Shift.refl μ, Mix.zero S μ hL, ?_⟩
      intro x hx
      simpa using (vnorm_iff hD.le).mp (hf x hx)
    | succ k ih =>
      obtain ⟨ν, y, hν, hy, hcap⟩ := ih (Nat.le_of_succ_le hk)
      have hu : D^2 - k*d ≤ D^2 := sub_le_self _ (by positivity)
      have hfail : ¬ S.Stationary ν L c ε f y := by
        intro hs
        have kn : k ≤ n := Nat.le_of_succ_le hk
        exact hno ⟨ν, y, hν.mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr kn) hcost),
          hy.mono kn, hcap.bdd hD.le hu, hs⟩
      unfold Stationary at hfail
      push Not at hfail
      obtain ⟨ρ, hρ, a, ha, hgap⟩ := hfail
      obtain ⟨τ, hτ, he⟩ := improve hD hL ht hr hd hd' (hf.shift (hν.trans hρ))
        (hcap.shift hρ) hu ha hgap.le
      refine ⟨τ, y + θ • (L • a - y), (hν.trans (hρ.trans hτ)).mono ?_,
        (((hy.shift hρ).update ha hL ht ht').shift hτ), ?_⟩
      · rw [Nat.cast_succ, add_mul, one_mul]
      · rw [Nat.cast_succ, add_mul, one_mul, ← sub_sub]
        exact he
  obtain ⟨ν, y, _, _, hcap⟩ := step n le_rfl
  exact (not_le_of_gt hn) (sub_nonneg.mp hcap.nonneg)

def fraction (D L ε : ℝ) : ℝ := ε / (1+(L*D+2*D)^2)

def gain (D L ε : ℝ) : ℝ := fraction D L ε * ε / 2

def count (D L ε : ℝ) : ℕ := ⌈D^2 / gain D L ε⌉₊ + 1

def expense (D L ε c : ℝ) : ℝ := count D L ε * (c + log (D^2 / gain D L ε))

theorem fit (S : Dictionary X V D) (hD : 1 ≤ D) (hL : 0 ≤ L) (he : 0 < ε)
    (he' : ε ≤ 1) (hc : 0 ≤ c) (hf : Bdd μ f D) :
    ∃ (ν : Law X) (y : X → V → ℝ),
      Shift μ ν (expense D L ε c) ∧ S.Mix ν L (count D L ε) y ∧ Bdd ν (f-y) D ∧
        S.Stationary ν L c ε f y := by
  have hD' := zero_lt_one.trans_le hD
  have hr := sq_nonneg (L*D + 2*D)
  have ht : 0 < fraction D L ε := by unfold fraction; positivity
  have ht' : fraction D L ε ≤ 1 := by
    rw [fraction, div_le_iff₀ (by positivity)]
    linarith only [hr, he']
  have hd : 0 < gain D L ε := by unfold gain; positivity
  refine fit_aux S hD' hL ht.le ht' ?_ hd ?_ ?_ ?_ hc hf
  · rw [fraction, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [he]
  · rw [gain, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  · unfold gain
    linarith only [(mul_le_of_le_one_left he.le ht').trans he', one_le_pow₀ (n := 2) hD]
  · rw [← div_lt_iff₀ hd, count, Nat.cast_succ]
    exact (Nat.le_ceil _).trans_lt (lt_add_one _)

end LogRank.ScaleModel.Dictionary
