module

public import LogRank.SolvableSquare.Model
public import LogRank.MonoidRows.Candidates
public import LogRank.MonoidRows.Mass

/-!
# The lower bound for a single monomial

Each ready letter contributes to one support set. Averaging the shift
and the shared probes detects at least its posterior weight, up to the
tensor loss. Thus a short list of candidate letters controls the sum of
posterior weights for that monomial.
-/
@[expose] public section
noncomputable section
namespace LogRank.SolvableSquare
open Entropy GroupEntropy CharacterMonoid CharacterMonoid.Key MonoidTest Finset Real
open MonoidRows Entropy.Law
open scoped Classical ComplexConjugate Matrix InnerProductSpace

variable {G A : Type} [Group G] [Fintype G] [Fintype A] {P : Table G A}
  {I : Type} [Fintype I] [DecidableEq I]
  {η : Law (Key P)} {K L : ℝ} {d D : ℕ}
  {u : Key P → G → ℂ} {dec : Key P → Key P → Key P}

namespace Lower

def fiber (η : Law (Key P)) (K : ℝ) (D : ℕ) (u : Key P → G → ℂ)
    (dec : Key P → Key P → Key P) (X : I → Key P) (s : Finset I) : Finset (Key P) :=
  univ.filter fun a => J η K X a = s ∧ Ready η K D u dec X a

variable {X : I → Key P} {s : Finset I} {a : Key P}

@[simp] theorem mem_fiber : a ∈ fiber η K D u dec X s ↔
    J η K X a = s ∧ Ready η K D u dec X a := by simp [fiber]

theorem polynomial_eq (X : I → Key P) (s : Finset I) (g : G) (ω : Noise I G) :
    poly η K D u dec X g ω s =
      ∑ b ∈ fiber η K D u dec X s, (p η (Fintype.card I) (∑ i, X i) b:ℂ) *
        test P (row X) s ω (shift g (u b) * charVal (dec b (∑ i, X i))) := by
  rw [poly,Stretched.Square.coeff,fiber,sum_filter,sum_filter]
  refine sum_congr rfl fun b _ => ?_
  by_cases hj : J η K X b = s <;> by_cases hr : Ready η K D u dec X b <;>
    simp only [hj,hr,token,ite_true,ite_false,true_and,false_and,mul_zero]

def averageCoeff (η : Law (Key P)) (K : ℝ) (D : ℕ) (u : Key P → G → ℂ)
    (dec : Key P → Key P → Key P) (X : I → Key P) (s : Finset I) : ℝ :=
  (uniform G).E fun g => (uniform (Noise I G)).E fun ω => ‖poly η K D u dec X g ω s‖

theorem averageCoeff_nn : 0 ≤ averageCoeff η K D u dec X s :=
  E_nonneg _ fun _ => E_nonneg _ fun _ => norm_nonneg _

theorem ready_lower (hu : ∀ a, Coeff (charVal a) (u a)) (hn : ∀ a, 0 < η a → size (u a) = 1)
    (ha : a ∈ fiber η K D u dec X s) :
    (1/2:ℝ)^D * p η (Fintype.card I) (∑ i, X i) a ≤ averageCoeff η K D u dec X s := by
  obtain ⟨he,hr⟩ := mem_fiber.mp ha
  have hdeg : s.card ≤ D := he ▸ hr.degree
  have hpow : (1/2:ℝ)^D ≤ (1/2:ℝ)^s.card :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hdeg
  refine (mul_le_mul_of_nonneg_right hpow (p_nn η _ _ _)).trans ?_
  simp only [averageCoeff,polynomial_eq]
  refine monomial_lower _ _ u (fun b => dec b (∑ i, X i)) hr.total ?_ (fun b _ => hu b)
    (fun b hb => hn _ (mem_fiber.mp hb).2.pos) (fun _ hb => (mem_fiber.mp hb).2.add)
    ?_ ha
  · intro b hb
    exact valid_left ((mem_fiber.mp hb).2.add ▸ hr.total)
  intro b hb g
  rw [← (mem_fiber.mp hb).1]
  exact (mem_fiber.mp hb).2.support g

variable (book : Finset I → (I → Key P) → Finset (Key P))

def hit (η : Law (Key P)) (K : ℝ) (D : ℕ) (u : Key P → G → ℂ)
    (dec : Key P → Key P → Key P) (X : I → Key P) (s : Finset I) (a : Key P) : Prop :=
  Ready η K D u dec X a ∧ a ∈ book s X

theorem list_lower (hu : ∀ a, Coeff (charVal a) (u a)) (hn : ∀ a, 0 < η a → size (u a) = 1)
    (hc : ∀ s X, ((book s X).card:ℝ) ≤ exp ((D:ℝ)^2/4)) (X : I → Key P) (s : Finset I) :
    (1/2:ℝ)^D * (∑ a, p η (Fintype.card I) (∑ i, X i) a *
      (if J η K X a = s ∧ hit book η K D u dec X s a then 1 else 0)) ≤
      exp ((D:ℝ)^2/4) * averageCoeff η K D u dec X s := by
  let T := univ.filter fun a => J η K X a = s ∧ hit book η K D u dec X s a
  have hsub : T ⊆ book s X := fun _ ha => (mem_filter.mp ha).2.2.2
  have hcard := (Nat.cast_le.mpr (card_le_card hsub)).trans (hc s X)
  simp only [mul_ite,mul_one,mul_zero,← sum_filter]
  rw [mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hcard averageCoeff_nn)
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun a ha => ready_lower hu hn
    (mem_fiber.mpr ⟨(mem_filter.mp ha).2.1,(mem_filter.mp ha).2.2.1⟩)

end Lower

end LogRank.SolvableSquare
