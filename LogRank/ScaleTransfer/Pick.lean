module

public import LogRank.ScaleTransfer.Aggregate

/-!
# Selecting a tuple on a given level

At every supported label we first choose a sample that works for all
future updates. The returned implication quantifies over those updates.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {K D R e τ F d : ℝ} {S J u q n : ℕ}
variable {H G P X : Type} [Fintype H] [Fintype G] [Fintype P] [Fintype X]
  {W : P → Type} [∀ i, Fintype (W i)]
  {N : Gauge (∀ i, W i)} {Y : Gauge G} {C : Matrix (∀ i, W i) (H × G) ℝ}
  {l l' : Family G} {Z : H × G → ℝ} {w : ∀ i, W i → ℝ}

namespace Regime

variable (r : Regime K D R e τ F d S J u q n)

def improves (N : Gauge (∀ i, W i)) (Y : Gauge G)
    (C : Matrix (∀ i, W i) (H × G) ℝ) (l : Family G)
    (c : Cover Z τ S) (j : Fin (J+1)) (p : Fin (sampleCount S) → H → ℝ) :=
  ∀ (b : Fin (sampleCount S) → G → ℝ) (D' : Directions G (signCount S))
    (a : Fin (sampleCount S) → Signs (signCount S)),
    LowError b (used Y D' a) (mesh S) → Violates N C (d*F^j.val) p b →
      r.aggregate N Y C (addList l Y D') c + mesh S ≤ r.aggregate N Y C l c

include r in
lemma sample_log {I : Type} [Fintype I] (hi : (Fintype.card I:ℝ) ≤ K^D) :
    logCard I ≤ (sampleSize S:ℝ) := by
  rw [sampleSize,Nat.cast_pow]
  exact (r.low_cost hi).trans (pow_le_pow_right₀ r.one (by decide))

theorem pick (o : Operators N Y C K D R S)
    (hw : N.adm (product w)) (c : Cover (Cᵀ *ᵥ product w) τ S)
    {j : Fin (J+1)} (hj : selectedLevel N Y C l (Cᵀ *ᵥ product w) τ F d j) :
    ∃ (p : Fin (sampleCount S) → H → ℝ) (y : Fin (sampleCount S) → G → ℝ),
      Candidate N Y C (family l) F (d*F^j.val) (levelScore τ F j) p y ∧
        r.improves N Y C l c j p := by
  let z := Cᵀ *ᵥ product w
  let α := d*F^j.val
  let h := topValue N Y C l z α
  have hα := (r.alpha_pos j).le
  let v := c.liftOf N C l α
  let μ := (c.weights N Y C l (rewardWeight S) (pricePenalty S) hα).law
  have hz := o.witness r.radius.le hw
  have hv : ∀ i, vnorm (v i) ≤ 1 := c.lift_norm N C l α
  have hg : ∀ i, |reward Y z (v i)| ≤ R := fun i => reward_bound _ hz (hv i)
  have hs : (sampleSize S:ℝ)^2048 ≤ sampleCount S := by
    rw [sampleCount,Nat.cast_pow]
  obtain ⟨a,ha,havg,hunif⟩ := sample_scores μ v (fun i => reward Y z (v i))
    (r.hundred.trans r.sample_size) (r.op_le.trans r.sample_size)
    (r.sample_log o.left) (r.sample_log o.right) (c.count.trans r.cost_covered)
    (o.second.trans r.sample_size) r.small_signs hs o.ybound hv hg
  let p := fun k => v (a k)
  let y := fun k => best Y z (p k)
  refine ⟨p,y,⟨fun k => (c.weights_pos (ha k)).1,fun _ => best_adm _ _ _,
    w,h,hw,hj.1,?_,top_ceiling _ _ _ _ _ hα,?_⟩,?_⟩
  · have hb : h - 3*(τ/100) ≤ μ.E (fun i => reward Y z (v i)) :=
      c.close_reward N Y C l r.reward_pos r.penalty_pos.le hα r.entropy_allowance
    have hl : τ ≤ h := (r.level_lower j).trans hj.1
    simp only [← response_pull]
    change 2*h/3 ≤ (∑ k, reward Y z (v (a k))) / (sampleCount S:ℝ)
    linarith only [hb,hl,havg,r.sample_loss,r.signal]
  · rcases hj.2 with hnext|hlin
    · left
      rw [mul_assoc,← pow_succ]
      intro x u hx hu
      exact (top_ceiling N Y C l w (r.alpha_pos (j.val+1)).le x u hx hu).trans hnext
    exact Or.inr hlin
  intro b D' choices he ht
  have hmass := update_mass r.radius o.op hv r.samples_pos r.tol (r.alpha_lower j)
    r.mesh_pos.le r.mesh_error r.sample_precision he hunif ht
  have hh := c.potential_drop r.radius o.op r.tol (hα := hα) (r.alpha_lower j)
    r.penalty_pos.le r.penalty_ratio hmass
  apply r.aggregate_drop c (old_subset l Y D') j
  rw [atLevel,atLevel,add_right_comm]
  exact add_le_add_left ((add_le_add_right r.enough_drop _).trans hh) _

end Regime

end LogRank.ScaleTransfer.Coord
