module
public import LogRank.SongZhang.Prediction

/-! Refining any existing observation by a recursive predictor. -/
@[expose] public section
noncomputable section
namespace LogRank.SongZhang.Gram
open Entropy PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {Y ι T Z : Type} [Fintype Y] [Fintype ι] [Fintype T] [Fintype Z]
  [DecidableEq ι] [DecidableEq Y]

namespace Model
variable (m : Model T ι) {p : Law Y} (o : Obs p Z)

omit [DecidableEq Y] in
lemma accurate_mono {v : Y → ι → ℝ} {j : ℕ} {b b' : ℝ}
    (h : m.Accurate o v j b) (h' : b ≤ b') : m.Accurate o v j b' :=
  fun z => (h z).trans (mul_le_mul_of_nonneg_right h' (quad_nonneg (m.psd j) z))

lemma predict {v : Y → ι → ℝ} (hw : White p v) {n D : ℝ}
    (hn : (Fintype.card ι:ℝ) ≤ n) (hn' : 1 ≤ n)
    (hd : ((m.F 1)⁻¹).trace ≤ D)
    (ht : ∀ t y, m.a t ⬝ᵥ v y = 0 ∨ m.a t ⬝ᵥ v y = 1) (l : ℕ) :
    ∃ (B : Type) (_ : Fintype B) (b : Obs p B),
      (∀ f, b.risk f ≤ o.risk f) ∧
      b.cost ≤ o.cost + (l:ℝ) * (log (2*n) * (4/m.k * D) + 2) ∧
      m.Accurate b v (l+1) ((1/2)^l + 4/m.M) := by
  have hM := m.Mpos
  have hk := m.kpos
  induction l with
  | zero =>
    refine ⟨Z,_,o,fun _ => le_rfl,by simp, m.accurate_mono o (m.accurate_init o hw) ?_⟩
    rw [pow_zero]
    exact le_add_of_nonneg_right (by positivity)
  | succ l ih =>
    obtain ⟨B,inst,b,hb,hbc,hba⟩ := ih
    refine ⟨B × Y,_,m.observe b v (l+1),fun f => (m.observe_risk b v _ f).trans (hb f),?_,?_⟩
    · have h₁ := m.observe_charge b hw (l+1) hn hn'
      have h₂ := ((m.first l).inverse (m.pd _) (m.pd _)).trace_le.trans hd
      have h₃ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂
        (by positivity : 0 ≤ 4/m.k)) (log_nonneg (by linarith : (1:ℝ) ≤ 2*n))
      rw [Nat.cast_succ]
      linarith
    · have h₁ := m.observe_accurate b hba (by positivity) hw ht
      refine m.accurate_mono _ h₁ ?_
      rw [pow_succ]
      exact le_of_eq (by ring)

lemma signed {v : Y → ι → ℝ} (hw : White p v) {n D : ℝ}
    (hn : (Fintype.card ι:ℝ) ≤ n) (hn' : 1 ≤ n)
    (hd : ((m.F 1)⁻¹).trace ≤ D) (s : ι → ℝ)
    (hs : ∀ y, (s ⬝ᵥ v y)^2 = 1)
    (ht : ∀ t y, m.a t ⬝ᵥ ((s ⬝ᵥ v y) • v y) = 0 ∨
      m.a t ⬝ᵥ ((s ⬝ᵥ v y) • v y) = 1) (l : ℕ) (hl : (1/2:ℝ)^l ≤ 1/m.M) :
    ∃ (B : Type) (_ : Fintype B) (b : Obs p B),
      (∀ f, b.risk f ≤ o.risk f) ∧
      b.cost ≤ o.cost + ((l:ℝ) * (log (2*n) * (4/m.k * D) + 2) + 1) ∧
      quad (b.cov v) s = 0 ∧ Dom (b.cov v) ((5/m.M) • m.F (l+1)) := by
  let r := fun y => s ⬝ᵥ v y
  obtain ⟨B,inst,b,hb,hbc,hba⟩ := m.predict o (white_sign hw hs) hn hn' hd ht l
  refine ⟨B × Y,_,b.withSign r,fun f => (b.withSign_risk r f).trans (hb f),?_,?_,?_⟩
  · linarith [b.withSign_cost r]
  · rw [Obs.cov_eval]
    exact b.withSign_zero r hs
  intro u
  rw [Obs.cov_eval,quad_smul,← b.withSign_identity r (fun y => u ⬝ᵥ v y) hs]
  refine (b.withSign_risk r _).trans ?_
  have t := m.accurate_mono b hba (b' := 5/m.M) ((add_le_add_left hl _).trans_eq (by ring)) u
  simpa only [dotProduct_smul,smul_eq_mul,r] using t

end Model
end LogRank.SongZhang.Gram
