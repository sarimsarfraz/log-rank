module

public import LogRank.MarkedPoly.Scene
public import LogRank.MarkedPoly.Abstract

/-!
# Assembling a marked scheme

The slot, recovery and conditional distribution estimates are
independent of the particular coefficient tests. The remaining
inputs are moment estimates and agreement on the actual records.
-/

@[expose] public section
noncomputable section
namespace LogRank.MarkedPoly
open Entropy Entropy.Law GroupEntropy CharacterMonoid CharacterMonoid.Key MonoidTest Finset Real
open scoped Classical ComplexConjugate InnerProductSpace Matrix

open MonoidRows
open MarkedRows (Scale GoodBook Balanced graph record listed)
open Stretched (small prob_mono_on prob_or absorb_exp)

variable {A I Δ : Type} [Fintype A] [AddCommMonoid A] [Fintype I] [DecidableEq I]
  [Fintype Δ] [Nonempty Δ]
  {μ : Law A} {K L : ℝ} {d D : ℕ} {book : Finset (I × A) → Finset A}

namespace Scene

variable (E : Scene μ K L D book)
  {B : A → Finset (A × A)} {ready : MarkedRows.Record I A → Prop}
  {single : MarkedRows.Record I A → Δ → ℂ} {joint : Pair I A → A × A → Δ → ℂ}

def compatible (ready : MarkedRows.Record I A → Prop) (single : MarkedRows.Record I A → Δ → ℂ)
    (joint : Pair I A → A × A → Δ → ℂ) (t : Pair I A) : Prop :=
  ready (E.pair t).1 ∧ ready (E.pair t).2 ∧
    single (E.pair t).1 * single (E.pair t).2 = joint t (t.2 E.j,t.2 E.k)

omit [Fintype Δ] [Nonempty Δ] in
theorem failure (h : Scale d D (Fintype.card I) K L)
    (hk : (draw μ I).prob (fun t => E.accurate t ∧ ¬ E.compatible ready single joint t) ≤
      exp (-30*(D:ℝ))) :
    (draw μ I).prob (fun x => ¬ (E.scheme B ready single joint).success x) ≤ exp (-20*(D:ℝ)) := by
  have he := (prob_or _ _ _).trans (add_le_add (E.accurate_bound h) hk)
  refine le_trans ?_ (he.trans ?_)
  · refine prob_mono_on _ fun t _ hf => ?_
    by_contra! hh
    obtain ⟨ha,hc⟩ := hh
    obtain ⟨hr,hs,he⟩ := hc ha
    exact hf ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hr⟩,
      mem_filter.mpr ⟨mem_univ _,hs⟩⟩,E.code_eq ha,E.decode_eq ha,he⟩
  have hm : exp (-40*(D:ℝ)) ≤ exp (-30*D) := exp_le_exp.mpr (by linarith only [h.D1])
  exact (add_le_add hm le_rfl).trans ((two_mul _).symm.le.trans
    (absorb_exp (by linarith only [h.large])))

theorem contradiction (h : Scale d D (Fintype.card I) K L)
    (hl : ∀ r, ready r → listed book r)
    (hsame : ∀ a, ∀ l ∈ B a, total l = a)
    (hshort : ∀ a, ((B a).card:ℝ) ≤ exp (D:ℝ))
    (hmiss : (μ.pair μ).prob (fun l => l ∉ B (total l)) ≤ exp (-5*L))
    (hk : (draw μ I).prob (fun t => E.accurate t ∧ ¬ E.compatible ready single joint t) ≤
      exp (-30*(D:ℝ)))
    (hfix : Fixed E.j E.k joint)
    (hunit : ∀ r, ready r → energy (single r) = 1)
    (horth : ∀ r, ready r → ∀ s, ready s → r.1 ≠ s.1 → ip (single r) (single s) = 0)
    (hprod : ∀ r, ready r → ∀ s, ready s → energy (single r * single s) ≤ (4:ℝ)^D)
    (hcross : ∀ p q : RecPair A (I × A), labels p ∈ B (level p) → labels q ∈ B (level q) →
      level p ≠ level q →
      ip (single p.1 * single p.2) (single q.1 * single q.2) = 0)
    (hj : ∀ t, 0 < draw μ I t → ∀ l ∈ B (E.sum t), energy (joint t l) ≤ 1)
    (hc : (draw μ I).E (fun t => energy (∑ l ∈ B (E.sum t),
      (√(weight μ l):ℂ) • joint t l)) ≤ exp (-20*(D:ℝ))) : False := by
  apply impossible (S := E.scheme B ready single joint) (D := D) (L := L)
  refine ⟨by linarith only [h.large],by linarith only [h.hL,h.D2],
    fun r hr => E.good.size r (hl r (mem_filter.mp hr).2),?_,
    hsame,hshort,hmiss,?_,?_,E.failure h hk,E.resample hfix,
    fun r hr => hunit r (mem_filter.mp hr).2,?_,?_,fun p _ q _ => hcross p q,hj,hc⟩
  · intro u
    let : DecidableEq (I × A) := fun x y => Classical.propDecidable (x = y)
    refine le_trans ?_ (E.good.card u)
    refine Nat.cast_le.mpr (card_le_card_of_injOn Prod.fst ?_ ?_)
    · intro r hr
      obtain ⟨hr,he⟩ := mem_filter.mp hr
      rw [← he]
      exact hl r (mem_filter.mp hr).2
    intro r hr s hs hh
    exact Prod.ext hh ((mem_filter.mp hr).2.trans (mem_filter.mp hs).2.symm)
  · exact E.balance.close.trans (exp_le_exp.mpr (by linarith only [h.D1]))
  · refine le_trans ?_ (E.balance.prune.trans (exp_le_exp.mpr (by linarith only [h.D1])))
    exact E_mono _ fun _ _ => prob_mono _ fun r hr => lt_of_not_ge hr
  · intro r hr s hs hne
    exact or_iff_not_imp_right.mpr fun h₂ => horth r (mem_filter.mp hr).2
      s (mem_filter.mp hs).2 (fun h₁ => hne (Prod.ext h₁ (not_not.mp h₂)))
  intro p hp
  obtain ⟨hr,hs⟩ := mem_product.mp hp
  exact hprod p.1 (mem_filter.mp hr).2 p.2 (mem_filter.mp hs).2

end Scene

end LogRank.MarkedPoly
