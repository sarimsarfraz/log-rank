module
public import LogRank.ScaleModel.Residual

/-! Converting weak correlation to a pointwise approximation. Normalizing
the residual by its local pairing removes the need to sort into dyadic cells. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel.Dictionary
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real
open scoped Classical Matrix

variable {X V : Type} [Fintype X] [Fintype V] {μ ν ρ : Law X} {c L D B ε : ℝ}
  {S : Dictionary X V D} {a y f : X → V → ℝ}

/-- Only one correlation threshold is needed for the correction fit. -/
def Weak (S : Dictionary X V D) (μ : Law X) (f : X → V → ℝ)
    (B c L ε : ℝ) : Prop :=
  ∀ ν : Law X, Shift μ ν B → ∀ z : X → V → ℝ, Bdd ν z 1 →
    (∀ x, 0 < ν x → ε / D ≤ z x ⬝ᵥ f x) →
    ∃ (ρ : Law X) (a : X → V → ℝ), Shift ν ρ c ∧ S.atom ρ a ∧
      4 * (ε / D) ≤ L * ρ.E (fun x => z x ⬝ᵥ a x)

def testCost (D c L ε : ℝ) : ℝ := log 2 + log 2 + c + log (L*D/(2*(ε/D)))

private def direction (r f : X → V → ℝ) (τ : ℝ) : X → V → ℝ :=
  fun x => (τ / (r x ⬝ᵥ f x)) • r x

private lemma direction_bdd (hD : 0 < D) (he : 0 < ε)
    (hr : Bdd ν y D) (hg : ∀ x, 0 < ν x → ε ≤ y x ⬝ᵥ f x) :
    Bdd ν (direction y f (ε/D)) 1 := by
  intro x hx
  have hp := he.trans_le (hg x hx)
  rw [direction, vnorm_scale, abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left (hr x hx) (by positivity)).trans ?_
  rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hD.ne', div_le_iff₀ hp, one_mul]
  exact hg x hx

private lemma direction_pair (he : 0 < ε)
    (hg : ∀ x, 0 < ν x → ε ≤ y x ⬝ᵥ f x) (x : X) (hx : 0 < ν x) :
    ε / D ≤ direction y f (ε/D) x ⬝ᵥ f x := by
  have hp := he.trans_le (hg x hx)
  rw [direction, smul_dotProduct, smul_eq_mul, div_mul_cancel₀ _ hp.ne']


private lemma high_case (hD : 0 < D) (he : 0 < ε) (hL : 0 < L)
    (hw : S.Weak μ f B c L ε) (hn : Shift μ ν B) (hr : Bdd ν y D)
    (hg : ∀ x, 0 < ν x → ε ≤ y x ⬝ᵥ f x) :
    ∃ (ρ : Law X) (a : X → V → ℝ),
      Shift ν ρ (c + log (L*D/(2*(ε/D)))) ∧ S.atom ρ a ∧
      ∀ x, 0 < ρ x → y x ⬝ᵥ f x ≤ y x ⬝ᵥ (L • a x) := by
  let z := direction y f (ε/D)
  have hz : Bdd ν z 1 := direction_bdd hD he hr hg
  obtain ⟨ρ, a, ht, ha, hp⟩ := hw ν hn z hz (direction_pair he hg)
  have hg' : 2*(ε/D) + 2*(ε/D) ≤ ρ.E (fun x => L * (z x ⬝ᵥ a x)) := by
    rw [Law.E_mul_left]
    linarith only [hp]
  have hm (x : X) (hx : 0 < ρ x) : L * (z x ⬝ᵥ a x) ≤ 2*(ε/D) + L*D := by
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    apply mul_le_mul_of_nonneg_left _ hL.le
    simpa only [one_mul] using
      (le_abs_self _).trans ((hz.shift ht).dot (S.bound ha) x hx)
  obtain ⟨σ, hs, hpair⟩ := Shift.of_gap ρ _ (by positivity) (by positivity) hg' hm
  refine ⟨σ, a, ht.trans hs, S.restrict hs ha, ?_⟩
  intro x hx
  have hd := he.trans_le (hg x ((ht.trans hs).support hx))
  have h := hpair x hx
  change 2*(ε/D) ≤ L * (direction y f (ε/D) x ⬝ᵥ a x) at h
  rw [direction, smul_dotProduct, smul_eq_mul, mul_left_comm, div_mul_eq_mul_div,
    le_div_iff₀ hd] at h
  rw [dotProduct_smul, smul_eq_mul]
  apply le_of_mul_le_mul_left _ (div_pos he hD)
  linarith only [h, mul_pos (div_pos he hD) hd]


private lemma paired (hw : S.Weak μ f B c L ε)
    (hD : 1 ≤ D) (hL : 2 ≤ L) (hc : 0 ≤ c) (he : 0 < ε) (he' : ε ≤ 1)
    (hρ : Shift μ ρ (B - log 2))
    (hy : Bdd ρ y D) :
    ∃ (σ : Law X) (a : X → V → ℝ),
      Shift ρ σ (log 2 + c + log (L*D/(2*(ε/D)))) ∧ S.atom σ a ∧
      ∀ x, 0 < σ x → y x ⬝ᵥ f x ≤ ε + y x ⬝ᵥ (L • a x) := by
  have hDp := zero_lt_one.trans_le hD
  have hLp : 0 < L := by linarith only [hL]
  let E := fun x => ε ≤ y x ⬝ᵥ f x
  by_cases hh : (2:ℝ)⁻¹ ≤ ρ.prob E
  · obtain ⟨τ, ht, hg⟩ := Shift.on_weight (by norm_num) hh
    obtain ⟨σ, a, hs, ha, h⟩ := high_case hDp he hLp hw
      (hρ.step ht (by linarith)) (hy.shift ht) hg
    refine ⟨σ, a, ht.step hs (by linarith), ha, ?_⟩
    exact fun x hx => (h x hx).trans (le_add_of_nonneg_left he.le)
  · have hl : (2:ℝ)⁻¹ ≤ ρ.prob (fun x => ¬E x) := by
      rw [Stretched.prob_not]
      linarith
    obtain ⟨τ, ht, hg⟩ := Shift.on_weight (by norm_num) hl
    have hlog : 0 ≤ log (L*D/(2*(ε/D))) := by
      apply log_nonneg
      rw [one_le_div (by positivity)]
      exact mul_le_mul hL ((div_le_self he.le hD).trans (he'.trans hD))
        (by positivity) hLp.le
    refine ⟨τ, 0, ht.mono (by linarith only [hc,hlog]), S.zero τ, ?_⟩
    intro x hx
    simpa only [Pi.zero_apply, smul_zero, dotProduct_zero, add_zero] using
      (le_of_not_ge (hg x hx))


/-- One fixed small threshold in the weak-correlation assertion suffices.
The extra budget over the finite descent consists of two restrictions by a half. -/
theorem correction_fit (hw : S.Weak μ f B c L ε)
    (hD : 1 ≤ D) (hL : 2 ≤ L) (hc : 0 ≤ c) (he : 0 < ε) (he' : ε ≤ 1)
    (hf : Bdd μ f D) (hb : expense D L ε (testCost D c L ε) + 2*log 2 ≤ B) :
    ∃ (ν : Law X) (y : X → V → ℝ), Shift μ ν B ∧ S.Mix ν L (count D L ε) y ∧
      Bdd ν (f-y) (2*√ε) := by
  have hDp := zero_lt_one.trans_le hD
  have hLp : 0 < L := by linarith only [hL]
  have h2 : 0 ≤ log 2 := log_nonneg (by norm_num)
  have htc : 0 ≤ testCost D c L ε := by
    have hlog : 0 ≤ log (L*D/(2*(ε/D))) := by
      apply log_nonneg
      rw [one_le_div (by positivity)]
      exact mul_le_mul hL ((div_le_self he.le hD).trans (he'.trans hD))
        (by positivity) hLp.le
    unfold testCost
    linarith only [hlog,h2,hc]
  obtain ⟨ν, y, hn, hm, hr, hs⟩ := S.fit hD hLp.le he he' htc hf
  let E := fun x => (f x-y x) ⬝ᵥ (f x-y x) ≤ 4*ε
  by_cases hh : (2:ℝ)⁻¹ ≤ ν.prob E
  · obtain ⟨ρ, ht, hg⟩ := Shift.on_weight (by norm_num) hh
    refine ⟨ρ, y, hn.step ht (by linarith only [hb,h2]), hm.shift ht, ?_⟩
    intro x hx
    rw [vnorm_iff (by positivity), mul_pow, sq_sqrt he.le, Pi.sub_apply]
    rw [show (2:ℝ)^2 = 4 by norm_num]
    exact hg x hx
  have hl : (2:ℝ)⁻¹ ≤ ν.prob (fun x => ¬E x) := by
    rw [Stretched.prob_not]
    linarith
  obtain ⟨ρ, ht, hg⟩ := Shift.on_weight (by norm_num) hl
  have ht' : Shift μ ρ (B - log 2) := hn.step ht (by linarith only [hb])
  obtain ⟨σ, a, ha, hat, hpair⟩ := paired hw hD hL hc he he' ht' (hr.shift ht)
  have hp := hs σ (ht.step ha (by unfold testCost; linarith)) a hat
  have hlo : 3*ε ≤ σ.E (fun x => (f x-y x) ⬝ᵥ (L • a x-y x)) := by
    refine σ.le_E_of_forall_le fun x hx => ?_
    have hh := hpair x hx
    have he₁ := lt_of_not_ge (hg x (ha.support hx))
    change 4*ε < (f x-y x) ⬝ᵥ (f x-y x) at he₁
    simp only [Pi.sub_apply] at hh
    rw [dotProduct_sub] at he₁ ⊢
    linarith only [hh, he₁]
  exfalso
  linarith only [hp,hlo,he]

#print axioms correction_fit

end LogRank.ScaleModel.Dictionary
