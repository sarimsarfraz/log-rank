module
public import LogRank.Array.Book
public import LogRank.MarkedPoly.Assemble
public import LogRank.MarkedPoly.Energy
/-! Scalar arrays with complex phases, indexed by an arbitrary finite abelian group. -/
@[expose] public section
noncomputable section
namespace LogRank.Scalar
open Entropy Entropy.Law MonoidTest Finset Real
open scoped Classical ComplexConjugate

variable {A I : Type} [Fintype A] [AddCommGroup A] [Fintype I] [DecidableEq I]
  {p μ : Law A} {σ : A → ℂ} {d D n : ℕ} {K L : ℝ}

open MarkedPoly MonoidRows
variable {book : Finset (I × A) → Finset A} {B : A → Finset (A × A)}

theorem cancellation (E : Scene μ K L D book) (hB : Lists μ σ D L B) :
    (draw μ I).E (fun t => energy (∑ l ∈ B (E.sum t), (√(weight μ l):ℂ) • test σ l)) ≤
      exp (-20*(D:ℝ)) := by
  let b a := ∑ l ∈ B a, (√(μ l.1 * μ l.2):ℂ) • test σ l
  have hb : ((μ.pair μ).push MarkedPoly.total).E
      (fun a => (denom μ a)⁻¹ * energy (b a)) ≤ exp (-100*(D:ℝ)) := by
    refine le_trans ?_ hB.energy_le
    refine sum_le_sum fun a _ => ?_
    change denom μ a * ((denom μ a)⁻¹ * energy (b a)) ≤ energy (b a)
    by_cases hd : denom μ a = 0
    · rw [hd,zero_mul]
      exact energy_nonneg _
    rw [← mul_assoc,mul_inv_cancel₀ hd,one_mul]
  rw [← score_law μ E.balance.distinct,E_push] at hb
  refine le_trans ?_ (hb.trans (exp_le_exp.mpr (by linarith only [Nat.cast_nonneg (α := ℝ) D])))
  refine E_mono _ fun t _ => le_of_eq ?_
  let a := E.sum t
  have he : (∑ l ∈ B a, (√(weight μ l):ℂ) • test σ l) = (√(denom μ a)⁻¹:ℂ) • b a := by
    unfold b
    rw [Finset.smul_sum]
    refine sum_congr rfl fun l hl => ?_
    rw [weight,MarkedPoly.total,hB.same a l hl,pair_apply,div_eq_inv_mul,
      sqrt_mul (inv_nonneg.mpr (show 0 ≤ denom μ a from nn _ _)),Complex.ofReal_mul,mul_smul]
  exact (congrArg energy he).trans (energy_root (inv_nonneg.mpr (nn _ _)) _)

theorem obstruction (h : MarkedRows.Scale d D (Fintype.card I) K L)
    (E : Scene μ K L D book) (hu : ∀ a, ‖σ a‖ = 1) (hB : Lists μ σ D L B) : False := by
  let single (r : MarkedRows.Record I A) := tone r.1 (σ r.1)
  refine E.contradiction h (ready := MarkedRows.listed book) (B := B)
    (single := single) (joint := fun _ => test σ)
    (fun _ hr => hr) hB.same hB.card hB.miss ?_ (fun _ _ _ _ _ => rfl)
    (fun r _ => tone_unit _ _ (hu r.1)) (fun _ _ _ _ he => tone_orth he _ _)
    ?_ ?_ (fun _ _ l _ => (test_unit hu l).le) (cancellation E hB)
  · have hm := (Stretched.prob_or _ _ _).trans
      (add_le_add (E.good.miss E.j) (E.good.miss E.k))
    refine ((draw μ I).prob_mono ?_).trans (hm.trans ?_)
    · intro t ht
      by_contra! hn
      exact ht.2 ⟨hn.1,hn.2,rfl⟩
    rw [← two_mul]
    exact Stretched.absorb_exp (by linarith only [h.L1,h.priceD])
  · intro r _ s _
    exact (test_unit hu (r.1,s.1)).le.trans (one_le_pow₀ (by norm_num))
  intro r s _ _ hr
  unfold single
  rw [tone_product,tone_product]
  exact tone_orth hr _ _

end LogRank.Scalar
