module
public import LogRank.ParkWeights.Pair

/-! Restricted Gibbs fibers, probability tests, arbitrary real weights and event masks. -/
@[expose] public section
noncomputable section
namespace LogRank.Park
open Entropy Entropy.Law Finset Real
open scoped Classical

open LogRank.Dyadic

variable {G : Type} [AddCommGroup G] [Fintype G]

open Weights

variable {w : Law G} {N : ℕ} {S : Finset G} {b : ℕ → ℝ} {R : ℝ}

/-- The support-restricted sum of squared prices, bounded at each total. -/
theorem restricted_splits (hb : ∀ x : G, x+x=0) (hw : ∀ x, 0 < w x) (hn : 1 ≤ N)
    (hl : LossOn w N S b) (h : G) :
    ∑ a ∈ S.filter (fun a => h-a ∈ S), k w N a (h-a)^2 ≤
      exp (D w h / N + (∑ i ∈ range N, b i) / (N:ℝ)) :=
  restricted hb hw hn hl h

/-- A squared norm bound before testing against the square root of any law. -/
theorem weighted_square (hb : ∀ x : G, x+x=0) (hw : ∀ x, 0 < w x) (hn : 1 ≤ N)
    (hl : LossOn w N S b) (hr : ∀ a ∈ S, ∀ c ∈ S, D w (a+c) ≤ R)
    (μ : Law G) (hs : Supported S μ) (u : G → G → ℝ) :
    (∑ h, (∑ a, k w N a (h-a) * (√(μ a * μ (h-a)) * u a (h-a)))^2) ≤
      factor N b R * (μ.pair μ).E (fun t => u t.1 t.2 ^ 2) := by
  rw [← array_norm]
  refine weighted_masked (restricted_uniform hb hw hn hl hr) (array μ u) ?_
  intro a c h
  rcases (μ.nn a).eq_or_lt with ha|ha
  · simp [array,← ha] at h
  rcases (μ.nn c).eq_or_lt with hc|hc
  · simp [array,← hc] at h
  exact ⟨hs a ha,hs c hc⟩

/-- A real pair weight and an arbitrary output probability law. -/
theorem weighted (hb : ∀ x : G, x+x=0) (hw : ∀ x, 0 < w x) (hn : 1 ≤ N)
    (hl : LossOn w N S b) (hr : ∀ a ∈ S, ∀ c ∈ S, D w (a+c) ≤ R)
    (μ ν : Law G) (hs : Supported S μ) (u : G → G → ℝ) :
    (∑ a, ∑ c, u a c * √(ν (a+c) * μ a * μ c) * k w N a c)^2 ≤
      factor N b R * (μ.pair μ).E (fun t => u t.1 t.2 ^ 2) :=
  masked hb hw hn hl hr μ ν u (fun a c ha hc _ => ⟨hs a ha,hs c hc⟩)

/-- An arbitrary event of supported pairs, including the empty event.
The input law may have additional mass outside the tested set. -/
theorem weighted_event (hb : ∀ x : G, x+x=0) (hw : ∀ x, 0 < w x) (hn : 1 ≤ N)
    (hl : LossOn w N S b) (hr : ∀ a ∈ S, ∀ c ∈ S, D w (a+c) ≤ R)
    (μ ν : Law G) (E : Finset (G × G)) (hs : ∀ t ∈ E, t.1 ∈ S ∧ t.2 ∈ S) :
    (∑ t ∈ E, √(ν (t.1+t.2) * μ t.1 * μ t.2) * k w N t.1 t.2)^2 ≤
      (∑ t ∈ E, μ t.1 * μ t.2) * factor N b R := by
  let u := fun a c => if (a,c) ∈ E then (1:ℝ) else 0
  have he : ∀ a c, 0 < μ a → 0 < μ c → u a c ≠ 0 → a ∈ S ∧ c ∈ S := by
    intro a c _ _ hu
    refine hs (a,c) ?_
    by_contra hn'
    exact hu (ite_eq_right hn')
  have h₁ : value w N μ ν u =
      ∑ t ∈ E, √(ν (t.1+t.2) * μ t.1 * μ t.2) * k w N t.1 t.2 := by
    have hf : univ.filter (fun t => t ∈ E) = E := by ext; simp
    calc
      _ = ∑ t ∈ univ.filter (fun t => t ∈ E), √(ν (t.1+t.2) * μ t.1 * μ t.2) * k w N t.1 t.2 := by
        simp only [sum_filter,value,Fintype.sum_prod_type,u,ite_mul,one_mul,zero_mul]
      _ = _ := by rw [hf]
  have h₂ : (μ.pair μ).E (fun t => u t.1 t.2 ^ 2) = ∑ t ∈ E, μ t.1 * μ t.2 := by
    simp only [Law.E,pair_apply,u,Prod.mk.eta,ite_pow,one_pow,zero_pow (by decide : 2 ≠ 0),
      mul_ite,mul_one,mul_zero,← sum_filter]
    simp
  rw [← h₁,← h₂,mul_comm _ (factor N b R)]
  exact masked hb hw hn hl hr μ ν u he

end LogRank.Park
