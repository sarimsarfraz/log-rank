module
public import LogRank.ScaleModel.Diffuse

/-! The weak-correlation assertion for a single normalized coefficient. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate


open ScaleCuts
namespace WeakPlan
variable {s : Stage} {a : Allowance} {p : ℕ} {d e z P S B t R θ δ ε Λ : ℝ}
  (q : WeakPlan s a p d e z P S B t R θ δ)
  {X U H Z : Type} [Fintype X] [Fintype U] [Fintype H] [Fintype Z]
  {μ ν : Law X} {u : X → U → ℝ} {h w : X → H → ℝ} {A F : Coeff p U H Z}

include q

lemma positive (hd : (Fintype.card U:ℝ) ≤ d) (he : (Fintype.card H:ℝ) ≤ e)
    (hz : (Fintype.card Z:ℝ) ≤ z)
    (hF : Op F (P*S^p)) (hA : Op (canonical A) (P*S^p))
    (hu : Bdd μ u 1) (hh : Bdd ν h 1) (hw : Bdd ν w 1)
    (hf : ∀ x, 0 < ν x → Op (atPower F (u x)) B)
    (ha : ∀ x, 0 < μ x → Caps A (u x) P S)
    (hreg : Scalar μ s.K (10*base) (fun x => power p (u x)))
    (hν : Shift μ ν (log 2+s.K^(5*base)))
    (hD : Bdd ν (deviation μ F A u h) (P+B*P))
    (ht : ∀ x, 0 < ν x → θ ≤ w x ⬝ᵥ deviation μ F A u h x) :
    ∃ (ρ : Law X) (y : X → H → ℝ), Shift ν ρ (s.K^(4*base)) ∧
      a.term ρ y ∧ δ ≤ ρ.E (fun x => w x ⬝ᵥ y x) := by
  have hU := (word_card_le q.hd hd (le_rfl : p ≤ p)).trans q.dimU
  obtain ⟨ρ,hρ,hr,hz',hzh⟩ := refresh_three s.reg q.reg le_rfl hU (he.trans q.dimH')
    ((hu.power p).shift hν) hw hh
  have hpair : θ ≤ ρ.E (fun x => w x ⬝ᵥ deviation μ F A u h x) :=
    ρ.le_E_of_forall_le fun x hx => ht x (hρ.support hx)
  have hP := q.hP
  have hB := q.hB
  have htime := s.hk0
  rcases split_test (hw.shift hρ) (by positivity : 0 < P+B*P) (hD.shift hρ)
      q.ht q.hwidth (by linarith only [q.high,q.ht]) q.project q.hslope hpair δ
    with ⟨y,hy,hlo⟩ | ⟨G,hG,hs,hlo⟩
  · exact ⟨ρ,y,hρ.mono ((le_add_of_nonneg_right (by positivity)).trans q.actCost),hy,hlo⟩
  have hc := hν.step hρ q.regCost
  have hb := (signedCut_stable hreg hu s.hk
    (by norm_num [base] : 0 < 3*base) (by norm_num [base]) q.size hc hA hF
    (zero_lt_one.trans_le q.hW) ((hw.shift hρ).transform hG) (hh.shift hρ)).trans q.stable
  have hn : θ/4 ≤ signedCut ρ F A u (fun x => G *ᵥ w x) h := by
    linarith only [hlo,hb,q.hδ',q.hδ]
  have hm : Mixed ρ s.K base (fun x => G *ᵥ w x) h := by
    simpa only [one_mulVec] using hG.mixed (Op.one H) hzh
  obtain ⟨σ,y,hσ,hy,hθ⟩ := q.diffuse hd he hz hF hA (hu.shift hc)
    (hh.shift hρ) (hw.shift hρ) (fun x hx => hf x (hρ.support hx))
    (fun x hx => ha x (hc.support hx)) hG (hG.scalar hz') hr hm hs hn
  exact ⟨σ,y,hρ.step hσ q.actCost,hy,hθ⟩

theorem weak (hd : (Fintype.card U:ℝ) ≤ d) (he : (Fintype.card H:ℝ) ≤ e)
    (hz : (Fintype.card Z:ℝ) ≤ z)
    (hF : Op F (P*S^p)) (hA : Op (canonical A) (P*S^p))
    (hu : Bdd μ u 1) (hh : Bdd ν h 1)
    (hf : ∀ x, 0 < ν x → Op (atPower F (u x)) B)
    (ha : ∀ x, 0 < μ x → Caps A (u x) P S)
    (hreg : Scalar μ s.K (10*base) (fun x => power p (u x)))
    (hν : Shift μ ν (log 2))
    (hD : Bdd ν (deviation μ F A u h) (P+B*P))
    (ht : θ = ε/a.P) (hΛ : 0 ≤ Λ) (hl : 4*θ ≤ Λ*δ) :
    (a.full X H).Weak ν (deviation μ F A u h) (s.K^(5*base)) (s.K^(4*base)) Λ ε := by
  intro ρ hρ w hw hp
  obtain ⟨σ,y,hσ,hy,hθ⟩ := q.positive hd he hz hF hA hu (hh.shift hρ) hw
    (fun x hx => hf x (hρ.support hx)) ha hreg (hν.trans hρ) (hD.shift hρ)
    (by rw [ht]; exact hp)
  refine ⟨σ,y,hσ,a.full_iff.mpr hy,?_⟩
  rw [← ht]
  exact hl.trans (mul_le_mul_of_nonneg_left hθ hΛ)

#print axioms weak

end WeakPlan
end LogRank.ScaleModel
