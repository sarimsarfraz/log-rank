module
public import LogRank.SimpleDegree.Exceptional.Eight.Odd

/-! The finite root basis has exactly 240 roots. -/
@[expose] public section
noncomputable section
namespace LogRank.Exceptional.Eight
open Finset
open scoped Classical Pointwise

open Subgroup Matrix
open scoped Matrix MatrixGroups


namespace Root

def encode : EvenCode ⊕ OddCode → Root := Sum.elim evenRoot oddRoot

lemma even_zero (a : EvenCode) : 2 ∣ (evenRoot a).coord 0 := by
  rcases a with ⟨p,a,b⟩
  exact even_div p a b 0

theorem encode_bijective : Function.Bijective encode := by
  constructor
  · rintro (a|a) (b|b) h
    · exact congrArg Sum.inl (evenRoot_injective h)
    · change evenRoot a = oddRoot b at h
      exact (odd_zero b (h ▸ even_zero a)).elim
    · change oddRoot a = evenRoot b at h
      exact (odd_zero a (h.symm ▸ even_zero b)).elim
    · exact congrArg Sum.inr (oddRoot_injective h)
  intro x
  by_cases he : 2 ∣ x.coord 0
  · obtain ⟨c,hc⟩ := even_cases x he
    exact ⟨Sum.inl c,hc⟩
  obtain ⟨c,hc⟩ := odd_cases x he
  exact ⟨Sum.inr c,hc⟩

def codeEquiv : (EvenCode ⊕ OddCode) ≃ Root := Equiv.ofBijective _ encode_bijective

instance : Fintype Root := Fintype.ofEquiv _ codeEquiv

lemma pair_card : Fintype.card Pair = 28 := by decide

theorem card : Fintype.card Root = 240 := by
  rw [← Fintype.card_congr codeEquiv]
  simp [EvenCode,OddCode,pair_card]

end Root
end LogRank.Exceptional.Eight
