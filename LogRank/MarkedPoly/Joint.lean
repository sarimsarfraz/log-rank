module

public import LogRank.MarkedPoly.Book
public import LogRank.MarkedPoly.Tests
public import LogRank.MarkedPoly.Energy

/-!
# The common test on a short pair list

For a fixed sum, all pair amplitudes feed one linear map. Removing
the shared square root of the density of that sum leaves exactly the
unconditional coefficient bundle.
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

namespace LocalData

variable (c : LocalData P I) {a : Key P} {f : G → ℂ}

/-- Linear test, defined as zero on a reducible total. -/
def mixed : (G → ℂ) →ₗ[ℂ] (Probes I G → ℂ) where
  toFun f := if (∑ i, c.X i) ≠ bad then c.eval f else 0
  map_add' f k := by
    by_cases he : (∑ i, c.X i) ≠ bad
    · simp only [ite_eq_left he]
      funext z
      have he : MonoidTest.shift z.1 (f+k) =
          MonoidTest.shift z.1 f + MonoidTest.shift z.1 k := rfl
      simp only [eval,test,he,add_mul,map_add,Pi.add_apply]
    simp only [he,ite_false,add_zero]
  map_smul' s f := by
    by_cases he : (∑ i, c.X i) ≠ bad
    · simp only [ite_eq_left he]
      funext z
      have he : MonoidTest.shift z.1 (s • f) = s • MonoidTest.shift z.1 f := rfl
      simp only [eval,test,he,smul_mul_assoc,map_smul,Pi.smul_apply,RingHom.id_apply]
    simp only [he,ite_false,smul_zero]

theorem mixed_eval (hc : (∑ i, c.X i) ≠ bad) (f : G → ℂ) : c.mixed f = c.eval f :=
  ite_eq_left hc

theorem mixed_contract (he : a + c.w = ∑ i, c.X i) (hf : Coeff (charVal a) f) :
    energy (c.mixed f) ≤ energy f := by
  by_cases hc : (∑ i, c.X i) ≠ bad
  · have ha : a+c.w ≠ bad := by rw [he]; exact hc
    rw [c.mixed_eval hc,energy,uniform_pair]
    refine E_le_of_forall_le _ fun g _ => ?_
    refine (test_second (row_simple hc) c.J (MonoidTest.shift g f * charVal c.w)).trans ?_
    rw [pair_energy ha (show Coeff _ (MonoidTest.shift g f) from hf.shift g)
      (charVal_simple c.w).coeff,energy_shift,(charVal_simple _).energy_one,mul_one]
  have hz : c.mixed f = 0 := ite_eq_right hc
  rw [hz,(energy_zero_iff _).mpr rfl]
  exact energy_nonneg _

end LocalData

variable {B : Key P → Finset (Key P × Key P)}

def bundle (μ : Law (Key P)) (u : Key P → G → ℂ) (B : Key P → Finset (Key P × Key P))
    (a : Key P) := ∑ l ∈ B a, (√(μ l.1 * μ l.2):ℂ) • (u l.1 * u l.2)

namespace Book

variable (h : Book μ u D L B) (c : LocalData P I) (a : Key P)
include h

theorem coeff (hu : ∀ b, Coeff (charVal b) (u b)) :
    Coeff (charVal a) (bundle μ u B a) := by
  refine coeff_sum _ _ fun l hl => Coeff.smul ?_ _
  obtain ⟨he,hv,_⟩ := h.good a l hl
  rw [← he] at hv ⊢
  exact pair_coeff hv (hu _) (hu _)

theorem mixed_unit (hu : ∀ b, Coeff (charVal b) (u b))
    (hn : ∀ b, 0 < μ b → size (u b) = 1)
    (he : a + c.w = ∑ i, c.X i) (l : Key P × Key P) (hl : l ∈ B a) :
    energy (c.mixed (u l.1 * u l.2)) ≤ 1 := by
  obtain ⟨hs,hv,h₁,h₂⟩ := h.good a l hl
  rw [← hs] at he hv
  refine (c.mixed_contract he (pair_coeff hv (hu _) (hu _))).trans ?_
  rw [pair_energy hv (hu _) (hu _),← size_sq,← size_sq,hn _ h₁,hn _ h₂,one_pow,one_mul]

theorem mixed_sum :
    (∑ l ∈ B a, (√(weight μ l):ℂ) • c.mixed (u l.1 * u l.2)) =
      (√(denom μ a)⁻¹:ℂ) • c.mixed (bundle μ u B a) := by
  rw [bundle,map_sum,Finset.smul_sum]
  refine sum_congr rfl fun l hl => ?_
  rw [map_smul,weight,total,(h.good a l hl).1,pair_apply,div_eq_inv_mul,
    sqrt_mul (inv_nonneg.mpr (show 0 ≤ denom μ a from nn _ _)),Complex.ofReal_mul,mul_smul]

theorem mixed_bound (hu : ∀ b, Coeff (charVal b) (u b))
    (he : a + c.w = ∑ i, c.X i) :
    energy (∑ l ∈ B a, (√(weight μ l):ℂ) • c.mixed (u l.1 * u l.2)) ≤
      (denom μ a)⁻¹ * energy (bundle μ u B a) := by
  have hv : 0 ≤ (denom μ a)⁻¹ := inv_nonneg.mpr (nn _ _)
  rw [h.mixed_sum,energy_root hv]
  exact mul_le_mul_of_nonneg_left (c.mixed_contract he (h.coeff a hu)) hv

theorem total_bound :
    ((μ.pair μ).push total).E (fun a => (denom μ a)⁻¹ * energy (bundle μ u B a)) ≤
      exp (-100*(D:ℝ)) := by
  refine le_trans ?_ h.cancel
  refine sum_le_sum fun a _ => ?_
  change denom μ a * ((denom μ a)⁻¹ * energy (bundle μ u B a)) ≤ energy (bundle μ u B a)
  by_cases hd : denom μ a = 0
  · rw [hd,zero_mul]
    exact energy_nonneg _
  rw [← mul_assoc,mul_inv_cancel₀ hd,one_mul]

end Book

end LogRank.MarkedPoly
