module

public import LogRank.Interaction.Transport.Test

/-! Multiplicity, the scalar commutant test and equality of characters. -/
@[expose] public section
noncomputable section
namespace LogRank.Interaction.Tensor
open GroupEntropy Finset Module
open scoped Matrix Kronecker ComplexConjugate Classical

variable {G ι κ α β : Type} [Group G] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  (U : URep G ι) (V : URep G κ) (a : URep G α) (b : URep G β)

abbrev mult := finrank ℂ (U.inter V)

theorem mult_zero_iff : mult U V = 0 ↔ U.inter V = ⊥ := Submodule.finrank_eq_zero

theorem has_map (h : mult U V ≠ 0) : ∃ M ∈ U.inter V, M ≠ 0 :=
  (Submodule.ne_bot_iff _).mp (mt (mult_zero_iff U V).mpr h)

theorem scalar_of_one (h : mult U U = 1) [Nonempty ι] : U.Scalar := by
  have hle : Submodule.span ℂ {(1 : Matrix ι ι ℂ)} ≤ U.inter U := by
    rw [Submodule.span_singleton_le_iff_mem,URep.mem_inter_iff]
    simp
  have he := Submodule.eq_of_le_of_finrank_le hle
    (by rw [finrank_span_singleton one_ne_zero]; exact h.le)
  intro M hM
  rw [← he,Submodule.mem_span_singleton] at hM
  exact hM.imp fun _ => Eq.symm

variable {U V}

theorem same_of_nonzero (hU : U.Scalar) (hV : V.Scalar) (h : mult U V ≠ 0) :
    U.chi = V.chi := by
  obtain ⟨M,hM,hn⟩ := has_map U V h
  exact hU.chi_eq hV hM hn

variable [Fintype G]

theorem mult_eq_of_sum {W : URep G α} {D : URep G β}
    (h : ∑ g, U.chi g * conj (V.chi g) = ∑ g, W.chi g * conj (D.chi g)) :
    mult U V = mult W D := by
  rw [URep.char_inner,URep.char_inner] at h
  exact Nat.cast_injective (R := ℂ)
    (mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) h)

theorem mult_congr {W : URep G α} {D : URep G β} (hu : U.chi = W.chi) (hv : V.chi = D.chi) :
    mult U V = mult W D := mult_eq_of_sum (by rw [hu,hv])

theorem one_of_same [Nonempty ι] (hU : U.Scalar) (h : U.chi = V.chi) :
    mult U V = 1 :=
  (mult_congr (rfl : U.chi = U.chi) h.symm).trans hU.inter_self

theorem same_iff [Nonempty ι] (hU : U.Scalar) (hV : V.Scalar) :
    U.chi = V.chi ↔ mult U V ≠ 0 :=
  ⟨fun h => by rw [one_of_same hU h]; exact one_ne_zero, same_of_nonzero hU hV⟩

theorem irreducible_iff [Nonempty ι] :
    U.Scalar ↔ (∑ g, U.chi g * conj (U.chi g)) = (Fintype.card G : ℂ) := by
  rw [URep.char_inner]
  constructor
  · intro h
    rw [h.inter_self,Nat.cast_one,mul_one]
  intro h
  refine scalar_of_one U (Nat.cast_injective (R := ℂ) ?_)
  rw [Nat.cast_one]
  exact (mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (h.trans (mul_one _).symm))

end LogRank.Interaction.Tensor
