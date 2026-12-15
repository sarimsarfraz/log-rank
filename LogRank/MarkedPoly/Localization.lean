module

public import LogRank.MarkedPoly.Model
public import LogRank.MarkedRows.Spec

/-!
# Local tests from the input marks
-/

@[expose] public section
noncomputable section
namespace LogRank.MarkedPoly
open Entropy Entropy.Law GroupEntropy CharacterMonoid CharacterMonoid.Key MonoidTest Finset Real
open scoped Classical ComplexConjugate InnerProductSpace Matrix

variable {G A : Type} [Group G] [Fintype G] [Fintype A] {P : Table G A}
  {I : Type} [Fintype I] [DecidableEq I]
  {μ : Law (Key P)} {K L : ℝ} {d D : ℕ} {u : Key P → G → ℂ}

open MonoidRows

/-- Each ready record admits a representative supported local test.
For every output index, the representative agrees with the actual
test on the full tuple except with the prescribed small probability. -/
structure Localization (μ : Law (Key P)) (u : Key P → G → ℂ) (K : ℝ) (D : ℕ)
    (book : Finset (I × Key P) → Finset (Key P))
    (ready : MarkedRows.Record I (Key P) → Prop)
    (localData : MarkedRows.Record I (Key P) → LocalData P I) : Prop where
  sound : ∀ r, ready r → MarkedRows.listed book r ∧ 0 < μ r.1 ∧
    (localData r).Valid D r.1 (u r.1)
  match_prob : ∀ j : I, (draw μ I).prob (fun t =>
    let r := MarkedRows.record μ K D t j
    ¬ (ready r ∧ ∀ g ω, (localData r).test (u r.1) g ω =
      MonoidTest.test P (row t.1) (J μ K t.1 (t.2 j)) ω
        (shift g (u (t.2 j)) * charVal (rest t.2 j)))) ≤ exp (-40*(D:ℝ))

end LogRank.MarkedPoly
