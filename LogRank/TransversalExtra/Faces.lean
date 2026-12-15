module

public import LogRank.TransversalParity.Core

/-!
# Counting partial transversals by codimension
-/

@[expose] public section
noncomputable section
namespace LogRank.Transversal
open Finset
open scoped Classical

variable {I X : Type}

namespace Triple

variable [Fintype I] {a : I → Fin 3 → X} {V : Finset X}

/-- Partial transversals missing exactly m positions. -/
def faces (a : I → Fin 3 → X) (m : ℕ) :=
  (family a).filter fun V => V.card + m = Fintype.card I

lemma partial_of_sub_word (x : I → Fin 3) (h : V ⊆ word a x) : V ∈ family a := by
  let y (i : I) : Option (Fin 3) := if a i (x i) ∈ V then some (x i) else none
  refine mem_image.mpr ⟨y,mem_univ _,?_⟩
  ext z
  constructor
  · intro hz
    obtain ⟨⟨i,t⟩,hp,rfl⟩ := mem_image.mp hz
    have hy : y i = some t := (mem_filter.mp hp).2
    unfold y at hy
    split at hy
    · rename_i hv
      rw [← Option.some.inj hy]
      exact hv
    contradiction
  intro hz
  obtain ⟨i,_,rfl⟩ := mem_image.mp (h hz)
  exact mem_image.mpr ⟨(i,x i),mem_filter.mpr ⟨mem_univ _,by simp [y,hz]⟩,rfl⟩

theorem faces_card (ha : Function.Injective (Function.uncurry a))
    {m : ℕ} (hm : m ≤ Fintype.card I) :
    (faces a m).card = 3^(Fintype.card I-m) * (Fintype.card I).choose m := by
  have he (V) (hv : V ∈ faces a m) : extensions (full a) V = 3^m := by
    obtain ⟨hv,he⟩ := mem_filter.mp hv
    rw [(completions ha hv).2,show Fintype.card I - V.card = m by omega]
  have hh (U) (hu : U ∈ full a) :
      ((faces a m).filter fun V => V ⊆ U).card = (Fintype.card I).choose m := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hu
    have hs : ((faces a m).filter fun V => V ⊆ word a x) =
        (word a x).powersetCard (Fintype.card I - m) := by
      ext V
      simp only [faces,mem_filter,mem_powersetCard]
      exact ⟨fun h => ⟨h.2,by have := h.1.2; omega⟩,
        fun h => ⟨⟨partial_of_sub_word x h.1,by omega⟩,h.1⟩⟩
    rw [hs,card_powersetCard,word_card ha,Nat.choose_symm hm]
  apply Nat.mul_right_cancel (show 0 < 3^m by positivity)
  calc
    _ = ∑ V ∈ faces a m, extensions (full a) V := by
      rw [sum_congr rfl he,sum_const,smul_eq_mul]
    _ = ∑ U ∈ full a, ((faces a m).filter fun V => V ⊆ U).card := by
      simp only [extensions,card_filter]
      rw [sum_comm]
    _ = ∑ _ ∈ full a, (Fintype.card I).choose m := sum_congr rfl hh
    _ = _ := by
      rw [sum_const,smul_eq_mul,full_card ha,mul_right_comm _ _ (3^m),
        ← pow_add,Nat.sub_add_cancel hm]

end Triple

end LogRank.Transversal
