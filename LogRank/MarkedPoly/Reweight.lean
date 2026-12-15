module

public import LogRank.MarkedPoly.Gap
public import LogRank.MarkedPoly.Fibers

/-!
# From recovered records to ordinary pair amplitudes

Every predicted pair contributes to at most one split of its marked
union. Its mass is the probability of that marked union and sum
times the normalized pair weight. Taking the square root extracts
the common prefactor.
-/

@[expose] public section
noncomputable section
namespace LogRank.MarkedPoly
open Entropy Entropy.Law GroupEntropy CharacterMonoid CharacterMonoid.Key MonoidTest Finset Real
open scoped Classical ComplexConjugate InnerProductSpace Matrix

variable {A M Ω B Δ : Type} [Fintype A] [AddCommMonoid A] [Fintype M] [Fintype Ω]
  [Fintype Δ] [Nonempty Δ]

namespace Scheme

variable (S : Scheme A M Ω B Δ) {D : ℕ} {L : ℝ}

def spectral (t : Tag M) (a : A) :=
  energy (∑ l ∈ S.book a, (√(weight S.μ l):ℂ) • S.signal t l)

def proxy (x : Ω) := S.spectral (S.tag x) (S.score x)

def combined (x : Ω) (t : Tag M) (a : A) :=
  energy (∑ p ∈ S.block t a, (√(S.predicted x p):ℂ) • S.product p)

omit [Fintype Δ] [Nonempty Δ] in
lemma β_average (x : Ω) (f : Tag M → A → ℝ) :
    (∑ t, ∑ a, S.β x a t * f t a) =
      (S.post x).E (fun y => f (S.tag y) (S.score y)) := by
  simp only [β,prob_E,← E_mul_right,← E_sum_finset]
  refine E_congr _ fun y _ => ?_
  rw [sum_eq_single_of_mem (S.tag y) (mem_univ _)]
  · rw [sum_eq_single_of_mem (S.score y) (mem_univ _)]
    · simp
    intro a _ ha
    simp [ha.symm]
  intro t _ ht
  exact sum_eq_zero fun _ _ => by simp [ht.symm]

variable {S} (h : S.Estimates D L)
include h

theorem decode_fiber {x : Ω} (hx : 0 < S.ν x) (t : Tag M) {a : A} {l : A × A}
    (hl : l ∈ S.book a) :
    (∑ p ∈ S.block t a with labels p = l, (√(S.predicted x p):ℂ) • S.product p) =
      (√(S.β x a t):ℂ) • (√(weight S.μ l):ℂ) • S.signal t l := by
  let T := (S.block t a).filter fun p => labels p = l
  let r := S.decode t l
  have eq : S.emits t l ↔ r ∈ T := by
    simp only [emits,T,r,mem_filter,mem_block]
    constructor
    · rintro ⟨hr,hc,he⟩
      exact ⟨⟨hr,hc,by rw [he]; exact hl,by rw [level,he,h.same a l hl]⟩,he⟩
    rintro ⟨⟨hr,hc,_,_⟩,he⟩
    exact ⟨hr,hc,he⟩
  have hz (p : RecPair A M) (hp : p ∈ T) (hne : p ≠ r) : S.predicted x p = 0 := by
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨hp,hc,_,_⟩ := S.mem_block.mp hp
    rw [predicted_eq h.resample hx hp,hc,he,ite_eq_right hne.symm]
  by_cases he : S.emits t l
  · have hr := eq.mp he
    obtain ⟨hp,hel⟩ := mem_filter.mp hr
    obtain ⟨hp,hc,_,ha⟩ := S.mem_block.mp hp
    rw [sum_eq_single_of_mem r hr,signal,ite_eq_left he]
    · rw [predicted_eq h.resample hx hp,ha,hc,hel,ite_eq_left (show S.decode t l = r by rfl),
        sqrt_mul (show 0 ≤ S.β x a t from prob_nn _ _),Complex.ofReal_mul,mul_smul]
    intro p hp hn
    rw [hz p hp hn,sqrt_zero,Complex.ofReal_zero,zero_smul]
  rw [signal,ite_eq_right he,smul_zero,smul_zero]
  exact sum_eq_zero fun p hp => by
    rw [hz p hp (fun hh => he (eq.mpr (hh ▸ hp))),sqrt_zero,Complex.ofReal_zero,zero_smul]

theorem combined_eq {x : Ω} (hx : 0 < S.ν x) (t : Tag M) (a : A) :
    S.combined x t a = S.β x a t * S.spectral t a := by
  rw [combined,spectral,← energy_root (show 0 ≤ S.β x a t from prob_nn _ _),Finset.smul_sum]
  have hm : ∀ p ∈ S.block t a, labels p ∈ S.book a := fun p hp => (S.mem_block.mp hp).2.2.1
  rw [← sum_fiberwise_of_maps_to hm]
  exact congrArg energy (sum_congr rfl fun _ hl => decode_fiber h hx t hl)

theorem combined_average {x : Ω} (hx : 0 < S.ν x) :
    (∑ t, ∑ a, S.combined x t a) = (S.post x).E S.proxy := by
  simp only [combined_eq h hx,S.β_average]
  rfl

end Scheme

end LogRank.MarkedPoly
