module
public import LogRank.Park.Charge

/-! Common variational quotient for a family and its sum family. -/
@[expose] public section
noncomputable section
namespace LogRank.Park
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [AddCommGroup G] [Fintype G]

namespace Family

variable (F : Family G)

/-- Preserve the interaction ratio while charging the entropy of
the componentwise sums as well as that of the original family. -/
def price (d r : ℝ) (U : AddSubgroup G) :=
  (F.sums.quotient U).h + (2+d)*(F.quotient U).h + 4*r*size U

variable {F} {d r : ℝ}

lemma price_bot (hd : F.e = d*F.h) : F.price d r ⊥ = 4 * F.h := by
  rw [price,h_bot,h_bot,h_sums,hd,size_bot]
  ring

lemma price_min (hd : F.e = d*F.h) (hh : 0 < F.h) (hs : F.Sparse r) :
    ∃ U : AddSubgroup G, 0 < (F.quotient U).h ∧
      ∀ V : AddSubgroup G, F.price d r U ≤ F.price d r V := by
  let := Fintype.ofInjective (fun U : AddSubgroup G => (U : Set G)) SetLike.coe_injective
  obtain ⟨U,_,hm⟩ := Finset.exists_min_image univ (F.price d r) univ_nonempty
  have ht (V : AddSubgroup G) := hm V (mem_univ V)
  rcases (F.quotient U).h_nn.eq_or_lt with hz|hp
  · have h0 := (F.sparse_iff r).mp hs U
    rw [← hz,sub_zero] at h0
    have h : F.price d r ⊥ ≤ F.price d r U := by
      rw [price_bot hd,price,← hz,mul_zero]
      linarith only [h0,(F.sums.quotient U).h_nn]
    exact ⟨⊥,by rwa [h_bot],fun V => h.trans (ht V)⟩
  exact ⟨U,hp,ht⟩

lemma price_ratio (hd : F.e = d*F.h) (hs : F.Sparse r) {U : AddSubgroup G}
    (h : F.price d r U ≤ F.price d r ⊥) : d*(F.quotient U).h ≤ (F.quotient U).e := by
  rw [price_bot hd,price,← sums_quotient,h_sums] at h
  linarith only [h,(F.sparse_iff r).mp hs U]

lemma price_sparse (hd : 0 ≤ d) {U : AddSubgroup G}
    (h : ∀ V : AddSubgroup G, F.price d r U ≤ F.price d r V) :
    (F.quotient U).Sparse (2*r) ∧ (F.quotient U).sums.Sparse (4*r) := by
  rw [sparse_iff,sparse_iff,← forall_and]
  intro W
  have ht := h (pre U W)
  rw [price,price,size_pre,← h_nested,← h_nested] at ht
  have hp := (F.quotient U).h_quotient_le W
  have hs := (F.sums.quotient U).h_quotient_le W
  rw [sums_quotient]
  have he : ((F.quotient U).sums.quotient W).h =
      ((F.sums.quotient U).quotient W).h := by
    simp only [quotient,sums,Family.h,proj_conv]
    rfl
  rw [he]
  constructor <;> linarith only [ht,hp,hs,mul_le_mul_of_nonneg_left hp hd]

theorem regularize (hd : F.e = d*F.h) (hh : 0 < F.h) (hs : F.Sparse r) :
    ∃ U : AddSubgroup G, 0 < (F.quotient U).h ∧ d*(F.quotient U).h ≤ (F.quotient U).e ∧
      (F.quotient U).Sparse (2*r) ∧ (F.quotient U).sums.Sparse (4*r) := by
  obtain ⟨U,hu,h⟩ := price_min hd hh hs
  have h0 : 0 ≤ d := nonneg_of_mul_nonneg_left (hd ▸ F.e_nn) hh
  exact ⟨U,hu,price_ratio hd hs (h ⊥),price_sparse h0 h⟩

end Family

end LogRank.Park
