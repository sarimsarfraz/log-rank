module
public import LogRank.TangentCoarse.FinalSize

/-!
# Uniform polynomial exponents for all search parameters
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open Filter TangentOptimize
variable {t : Tools} {p : Plan t}

lemma program_size (t : Tools) : Poly (trialBase t) (fun p => programSize p.D p.cap) := by
  have c := Factor.cnst (trialBase t) (by norm_num : (1:ℝ) ≤ 2)
  have d := (Factor.cnst _ (by norm_num : (1:ℝ) ≤ 5)).mul (Factor.dim (t := t)).big
  have h := c.mul (c.mul ((Factor.cap.add (Factor.cnst _ le_rfl)).mul d))
  have h₁ := Poly.cnst (trialBase t) (show 0 ≤ 2+log 5 by
    linarith only [log_nonneg (by norm_num : (1:ℝ) ≤ 5)])
  exact (h₁.add h.cost).add (Poly.cnst _ (by norm_num [rate]))

lemma high_prog (t : Tools) :
    ∀ᶠ p in high t, ∀ m : ℝ, 1 ≤ m → m ≤ p.cap → programSize p.D m ^ t.G ≤ log p.K := by
  filter_upwards [((program_size t).pow t.G).second] with p hh
  intro m hm hm'
  have hd := p.d0
  have hw : 1 ≤ 2*(2*((m+1)*(5*p.D))) := by
    have h : 1 ≤ (m+1)*(5*p.D) :=
      one_le_mul_of_one_le_of_one_le (by linarith) (by linarith only [p.d1])
    linarith only [h]
  have he : 0 ≤ programSize p.D m := by
    unfold programSize
    linarith only [log_nonneg hw,log_nonneg (by norm_num : (1:ℝ) ≤ 5),
      show 0 ≤ 1/rate by norm_num [rate]]
  refine (pow_le_pow_left₀ he ?_ t.G).trans hh
  unfold programSize
  gcongr

lemma high_exponent (t : Tools) :
    ∃ B : ℕ, ∀ᶠ p in high t, p.cap ≤ (p.m₀:ℝ)^(ratio p.D ^ B) ∧ p.b ≤ (2+p.D)^B ∧
      gain p.K p.D p.δ B * p.top ≤ 0.03 := by
  have htop := (Factor.cnst (seedBase t) (by norm_num : (1:ℝ) ≤ 100)).mul Factor.top
  obtain ⟨n,hn⟩ := htop.cost.bound
  obtain ⟨j,hj⟩ := (Poly.plan_b (t := t)).bound
  let B := (t.B+4)*(t.A+20) + j + n
  refine ⟨B,?_⟩
  filter_upwards [hn,hj] with p hl hb
  refine ⟨rpow_le_rpow_of_exponent_le p.m1
    (pow_le_pow_right₀ p.ratio_one (by unfold Plan.capExp B; omega)),
    hb.trans (pow_le_pow_right₀ ((arityBase t).one p) (by unfold B; omega)),?_⟩
  have hl' := hl.trans (pow_le_pow_right₀ p.small_one (by unfold B; omega : n ≤ B))
  have ht := zero_lt_one.trans_le p.top_one
  have hh := (log_le_iff_le_exp (by positivity : 0 < 100*p.top)).mp hl'
  change exp (-(p.small^B)) * p.top ≤ 0.03
  rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)]
  change 100*p.top ≤ exp (p.small^B) at hh
  linarith only [hh,ht]

lemma high_checks (t : Tools) :
    ∃ B H : ℕ, ∀ᶠ p in high t, ∀ h : ℕ, H ≤ h → p.Checks B h := by
  obtain ⟨B,hB⟩ := high_exponent t
  obtain ⟨H,hH⟩ := high_quantum t
  have hname := ((Factor.cnst (trialBase t) (by norm_num : (1:ℝ) ≤ 2)).add
    Factor.plan_names.big).tiny
  have hdeg := ((Factor.plan_b (t := t)).pow 1000).fit_one
  have hprep := (((Factor.prep (t := t)).add Poly.sigma).pow t.N).second
  refine ⟨B,H,?_⟩
  filter_upwards [hB,hH,high_paths t,hname,hdeg,hprep,high_reg t (by norm_num :
    (1:ℝ) ≤ 2),high_prog t] with p hb hh hq hn hd hp hs hg
  exact fun h he => ⟨hq,hb.1,hb.2.1,hb.2.2,hn,hd,hp,hs,hg,hh h he⟩

theorem calibrated (t : Tools) : ∃ B H : ℕ, Calibrated t B H := by
  obtain ⟨B,H,hH⟩ := high_checks t
  obtain ⟨n,hn⟩ := high_iff.mp hH
  refine ⟨B,max n H,fun p hl hu => hn p ?_ _ (le_max_right _ _)⟩
  exact Plan.Large.down (p := p) ⟨hl,hu⟩ (le_max_left _ _)

theorem calibrated_search (t : Tools) : ∃ B H : ℕ, Search t.C t.L B H := by
  obtain ⟨B,H,h⟩ := calibrated t
  exact ⟨B,H,search_of_calibrated h⟩

end LogRank.TangentCoarse

