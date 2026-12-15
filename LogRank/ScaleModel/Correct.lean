module
public import LogRank.ScaleModel.Weak

/-! Uniformly fitting the self correction of a normalized coefficient. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate


open ScaleCuts
namespace WeakPlan
variable {s : Stage} {a : Allowance} {p : ℕ} {d e z P S B t R θ δ ε Λ N : ℝ}
  (q : WeakPlan s a p d e z P S B t R θ δ)
  {X U H Z : Type} [Fintype X] [Fintype U] [Fintype H] [Fintype Z]
  {μ ν : Law X} {u : X → U → ℝ} {h : X → H → ℝ} {A F : Coeff p U H Z}

def FitReady (s : Stage) (a : Allowance) (θ δ ε Λ N : ℝ) : Prop :=
  θ = ε/a.P ∧ 4*θ ≤ Λ*δ ∧ 2 ≤ Λ ∧ 0 < ε ∧ ε ≤ 1 ∧
    Dictionary.expense a.P Λ ε (Dictionary.testCost a.P (s.K^(4*base)) Λ ε) +
      2 * log 2 ≤ s.K^(5*base) ∧ (Dictionary.count a.P Λ ε:ℝ) ≤ N

include q

lemma fitted (hr : FitReady s a θ δ ε Λ N)
    (hd : (Fintype.card U:ℝ) ≤ d) (he : (Fintype.card H:ℝ) ≤ e)
    (hz : (Fintype.card Z:ℝ) ≤ z)
    (hF : Op F (P*S^p)) (hA : Op (canonical A) (P*S^p))
    (hu : Bdd μ u 1) (hh : Bdd ν h 1)
    (hf : ∀ x, 0 < ν x → Op (atPower F (u x)) B)
    (ha : ∀ x, 0 < μ x → Caps A (u x) P S)
    (hreg : Scalar μ s.K (10*base) (fun x => power p (u x)))
    (hν : Shift μ ν (log 2)) (hD : Bdd ν (deviation μ F A u h) (P+B*P)) :
    ∃ (ρ : Law X) (y : X → H → ℝ), Shift ν ρ (s.K^(5*base)) ∧
      Expressed ρ a.q y (N*a.d) (N*a.e) (Λ*a.P) (a.S*N) ∧
      Bdd ρ (deviation μ F A u h - y) (2*√ε) := by
  obtain ⟨ht,hl,hΛ,he₀,he₁,hcost,hN⟩ := hr
  have hk := s.hk0
  have hP := q.hP
  have hB := q.hB
  have hΛ' : 0 < Λ := by linarith only [hΛ]
  have hw := q.weak hd he hz hF hA hu hh hf ha hreg hν hD ht hΛ'.le hl
  have hp : P+B*P ≤ a.P := (le_mul_of_one_le_left (by positivity)
    (padFactor_one _)).trans q.project
  obtain ⟨ρ,y,hρ,hy,he'⟩ := Dictionary.correction_fit hw a.hP hΛ
    (by positivity) he₀ he₁ (hD.mono hp) hcost
  exact ⟨ρ,y,hρ,a.aggregate hy hΛ' ((count_ge _ _ _).trans hN) hN,he'⟩

lemma cover_main : (2+s.D+1/(10*base)+log (2*R))^s.L ≤ log s.K := by
  have h1 : s.a ≤ 10*base := s.ha1.trans (by norm_num [base])
  have h2 := s.ha0
  have h3 := s.hd
  have h4 := q.pair.hR
  refine le_trans ?_ q.cover
  have h5 : 0 < 10*base := by norm_num [base]
  have h6 : 0 ≤ log (2*R) := log_nonneg (by linarith only [h4])
  gcongr

lemma normalized {M : Normalization μ (fun x => atPower A (u x))}
    (hr : FitReady s a θ δ ε Λ N)
    (hd : (Fintype.card U:ℝ) ≤ d) (he : (Fintype.card H:ℝ) ≤ e)
    (hz : (Fintype.card Z:ℝ) ≤ z)
    (hu : Bdd μ u 1) (hh : Bdd μ h 1)
    (ha : ∀ x, 0 < μ x → Caps A (u x) P S)
    (hA : Op A (P*S^p))
    (hreg : Scalar μ s.K (10*base) (fun x => power p (u x)))
    (hB : 2*multiplier s.C s.D (10*base) ≤ B) :
    ∃ (ρ : Law X) (y : X → H → ℝ), Shift μ ρ (log 2+s.K^(5*base)) ∧
      (∀ x, 0 < ρ x → Op (M.L x) B) ∧
      Expressed ρ a.q y (N*a.d) (N*a.e) (Λ*a.P) (a.S*N) ∧
      Bdd ρ (M.correction h - y) (2*√ε) := by
  have hU := (word_card_le q.hd hd (le_rfl : p ≤ p)).trans q.dimU
  obtain ⟨ν,hν,hL⟩ := Normalization.pencil (F := A) (u := fun x => power p (u x))
    s.operator s.hk s.hd q.pair.hR (by norm_num [base] : 0 < 10*base)
    (by norm_num [base]) q.cover_main hU (he.trans q.dimH') (hz.trans q.dimZ')
    (hA.mono q.hWR) (hu.power p) hreg M
  have hL' (x : X) (hx : 0 < ν x) := (hL x hx).mono hB
  have hD := M.correction_bound (hh.shift hν) (zero_le_one.trans q.hP)
    (fun x hx => (ha x hx).value) hL' hν
  let F := A * ((1 : Mat (Word U p)) ⊗ₖ M.E)
  have hF : Op F (P*S^p) := hA.on_right (by
    simpa only [one_mul] using (Op.one (Word U p)).kron M.contract)
  have hFL (x : X) : atPower F (u x) = M.L x := atPower_input _ _ _
  have hcorr : deviation μ F A u h = M.correction h := by
    funext x
    simp only [deviation,Normalization.correction,hFL]
  obtain ⟨ρ,y,hρ,hy,he'⟩ := q.fitted hr hd he hz hF hA.canonical hu (hh.shift hν)
    (fun x hx => (hFL x).symm ▸ hL' x hx) ha hreg hν (hcorr.symm ▸ hD)
  rw [hcorr] at he'
  exact ⟨ρ,y,hν.trans hρ, fun x hx => hL' x (hρ.support hx),hy,he'⟩

end WeakPlan
end LogRank.ScaleModel
