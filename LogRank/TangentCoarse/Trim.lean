module
public import LogRank.TangentCoarse.Normalize

/-!
# An isotropic mark with simultaneous concentration of its powers
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

variable {X U V : Type} [Fintype X] [Fintype U] [Fintype V]
    {μ ν : Law X} {v : X → V → ℝ} {K σ a : ℝ} {j Q : ℕ}

def Powers (μ : Law X) (K a : ℝ) (Q : ℕ) (v : X → V → ℝ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ Q → Scalar μ K a (fun x => power j (v x))

lemma iso_of_spread (u : Signal μ V)
    (hs : Spread μ u.v (2*(Fintype.card V:ℝ)⁻¹)) : u.ensemble.Isotropic 2 := by
  intro F hF
  change μ.E (fun x => quad F (u.v x)) ≤ _
  rw [trace_second,trace_mul_comm]
  refine ((spread_iff.mp hs).pair hF).trans_eq ?_
  rw [Matrix.smul_mul,Matrix.one_mul,trace_smul,smul_eq_mul]
  ring

lemma trimmed_spread (h : Spread μ v ((3/2)*(Fintype.card V:ℝ)⁻¹))
    (hν : Shift μ ν (log (21/20))) (hl : ∀ x, 0 < ν x → 9/10 ≤ vnorm (v x)) :
    Spread ν (fun x => direction (v x)) (2*(Fintype.card V:ℝ)⁻¹) := by
  intro y
  calc
    _ ≤ ν.E (fun x => (10/9)^2*(v x ⬝ᵥ y)^2) := by
      apply ν.E_mono
      intro x hx
      change ((vnorm (v x))⁻¹ • v x ⬝ᵥ y)^2 ≤ _
      rw [smul_dotProduct,smul_eq_mul,mul_pow]
      have hb : (vnorm (v x))⁻¹ ≤ 10/9 := by
        rw [inv_le_iff_one_le_mul₀ (by linarith only [hl x hx] : 0 < vnorm (v x))]
        linarith only [hl x hx]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (inv_nonneg.mpr (vnorm_nn _)) hb 2) (sq_nonneg _)
    _ ≤ (21/20)*((10/9)^2*μ.E (fun x => (v x ⬝ᵥ y)^2)) := by
      rw [Law.E_mul_left,Law.E,Law.E,mul_left_comm (21/20:ℝ),mul_sum _ _ (21/20:ℝ)]
      refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by norm_num)
      intro x _
      have ht := hν x
      rw [exp_log (by norm_num)] at ht
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ht (sq_nonneg _)
    _ ≤ _ := by
      linarith only [h y,mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ)
        (Fintype.card V))) (dot_nn y)]

lemma normalize_power (q : Slack K σ) (ha : σ ≤ a) (ha' : a ≤ 1)
    {A : Mat V} (hA : Op A 1) (u : Signal μ V) (hν : Shift μ ν 1)
    (hc : Scalar μ K a (fun x => power j (u.v x)))
    (hN : (j:ℝ)*tiny K σ ≤ 1)
    (hl : ∀ x, 0 < ν x → 1-tiny K σ^2 ≤ vnorm (A *ᵥ u.v x)) :
    Scalar ν K (a-σ) (fun x => power j (direction (A *ᵥ u.v x))) := by
  have hT : Op (tensorMap fun _ : Fin j => A) 1 := by
    simpa using Op.product (U := fun _ : Fin j => V) (V := fun _ : Fin j => V) (fun _ => hA)
  refine normalized_scalar q.two q.pos ha ha' q.log_small hc (signal_bdd (u.copies j)) hν hT ?_ ?_
  · intro x hx
    rw [power_map,power_norm]
    refine q.denominator.trans ?_
    have ht := one_add_mul_le_pow (show -2 ≤ -(tiny K σ)^2 by
      linarith only [q.lpow_one 2]) j
    have hb : (j:ℝ)*tiny K σ^2 ≤ tiny K σ := by
      rw [sq,← mul_assoc]
      exact mul_le_of_le_one_left q.lpos.le hN
    refine le_trans ?_ (pow_le_pow_left₀ (sub_nonneg.mpr (q.lpow_one 2)) (hl x hx) j)
    rw [sub_eq_add_neg]
    linarith only [ht,hb,q.lle]
  intro x _
  rw [power_map,power_norm,TangentCoarse.direction,power_smul,inv_pow]


lemma norm_trimmed {A : Mat V} (hA : Op A 1) {u : V → ℝ} (hu : vnorm u = 1)
    {w : ℝ} (h : vnorm (u - A *ᵥ u)^2 ≤ w^4) :
    1-w^2 ≤ vnorm (A *ᵥ u) ∧ vnorm (A *ᵥ u) ≤ 1 ∧ vnorm (A *ᵥ u - u) ≤ w^2 := by
  have hr : vnorm (u - A *ᵥ u) ≤ w^2 :=
    le_of_sq_le_sq (h.trans_eq (by ring)) (sq_nonneg _)
  have hv := vnorm_add (A *ᵥ u) (u - A *ᵥ u)
  rw [add_sub_cancel,hu] at hv
  refine ⟨by linarith,(vnorm_small hA.small _).trans hu.le,?_⟩
  rw [← neg_sub,vnorm_neg]
  exact hr

lemma direction_trimmed {v u : V → ℝ} {w : ℝ} (hw : w^2 < 1)
    (h : 1-w^2 ≤ vnorm v ∧ vnorm v ≤ 1 ∧ vnorm (v-u) ≤ w^2) :
    vnorm (direction v - u) ≤ 2*w^2 := by
  have hd := direction_dist (lt_of_lt_of_le (sub_pos.mpr hw) h.1) zero_lt_one
  rw [inv_one,one_smul,div_one,abs_of_nonneg (sub_nonneg.mpr h.2.1)] at hd
  have hu := vnorm_add (direction v - v) (v - u)
  rw [sub_add_sub_cancel] at hu
  linarith only [hd,h.1,h.2.2,hu]

/-- A single spectral trim on the regularized law gives both the operator
upper bound for the inverse theorem and scalar concentration of all powers.
Only a small trace error is charged for this last normalization. -/
theorem trim_powers (q : Slack K σ) (ha : σ ≤ a) (ha' : a ≤ 1)
    (u : Signal μ V) (hc : Scalar μ K a u.v) (hP : Powers μ K a Q u.v)
    (hF : Flat μ u.v (tiny K σ^10)) (hq : (Q:ℝ)*tiny K σ ≤ 1) :
    ∃ (ν : Law X) (v : Signal ν V), Shift μ ν 1 ∧
      Scalar ν K (a-σ) v.v ∧ Powers ν K (a-σ) Q v.v ∧ v.ensemble.Isotropic 2 ∧
      Flat ν v.v (tiny K σ) ∧ Bdd ν (v.v - u.v) (2*tiny K σ^2) := by
  obtain ⟨A,hA,hE,hM⟩ := hF.trim
  have h₀ := q.lpos
  have hl : tiny K σ ^ 2 ≤ 1/10 := by
    linarith only [q.lpow (by decide : 1 ≤ 2),q.lle]
  obtain ⟨ν,hν,hr⟩ := small_event (by positivity : 0 < tiny K σ ^ 4)
    (fun x => sq_nonneg (vnorm (u.v x - A *ᵥ u.v x))) (hM.trans (by
      linarith only [q.absorb (by norm_num : (300:ℝ) ≤ 10^6) (by decide : 4 < 10)]))
  have hs := hν.mono event_cost
  have hg (x) (hx : 0 < ν x) :=
    norm_trimmed hA (signal_norm u (hν.support hx)) (hr x hx)
  have hg' (x) (hx : 0 < ν x) : 9/10 ≤ vnorm (A *ᵥ u.v x) :=
    le_trans (by linarith only [hl]) (hg x hx).1
  let v : Signal ν V := ⟨fun x => direction (A *ᵥ u.v x), fun x hx =>
    direction_unit (lt_of_lt_of_le (by norm_num) (hg' x hx))⟩
  have he : Bdd ν (v.v - u.v) (2*tiny K σ^2) := fun x hx =>
    direction_trimmed (by linarith only [hl]) (hg x hx)
  refine ⟨ν,v,hs,?_,?_,iso_of_spread _ (trimmed_spread hE hν hg'),?_,he⟩
  · exact normalized_scalar q.two q.pos ha ha' q.log_small hc (signal_bdd u)
      hs hA (fun x hx => q.denominator.trans
        ((q.lle.trans (by norm_num)).trans (hg' x hx))) (fun x _ => rfl)
  · intro j hj hj'
    exact normalize_power q ha ha' hA u hs (hP j hj hj')
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj') h₀.le).trans hq)
      (fun x hx => (hg x hx).1)
  have hνF := hF.transfer (q.stable ha ha' (signal_bdd u) hc (q.shift_one ha hs))
  refine (hνF.transfer (cov_dist (signal_bdd v) ((signal_bdd u).shift hs) he)).mono ?_
  linarith only [q.lpow (by decide : 2 ≤ 10),q.lpow (by decide : 2 ≤ 50),
    q.absorb (by norm_num : (6:ℝ) ≤ 10^6) (by decide : 1 < 2)]

end LogRank.TangentCoarse

