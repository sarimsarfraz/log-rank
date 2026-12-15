module

public import LogRank.TransversalExtra.Slice

/-!
# Forced pairs of nonzero even coefficients
-/

@[expose] public section
noncomputable section
namespace LogRank.Transversal
open Finset
open scoped Classical

variable {I X : Type}

open Energy Triple Adjacent

variable [Fintype I] {a : I → Fin 3 → X} {b : Finset X → ℤ}

/-- At a zero coordinate, the sum on its immediate upper layer is divisible
by four. The coordinate need not be a partial transversal. -/
lemma Pattern.zero_parent (h : Pattern a b 4)
    (hb : BitPolynomial (ground a) b (Fintype.card I)) (T : Finset X)
    (ht : T.card < Fintype.card I)
    (hz : scaled (ground a) b (Fintype.card I) T = 0) :
    4 ∣ up (ground a) (scaled (ground a) b (Fintype.card I)) 1 T := by
  let m : ℤ := ((Fintype.card I - T.card - 1 : ℕ) : ℤ)
  have h₀ : up (ground a) (scaled (ground a) b (Fintype.card I)) 0 T = 0 := by
    rw [up_eq]
    simp only [Nat.choose_zero_right,Nat.cast_one,one_mul]
    rw [cone,sum_filter]
    exact hz
  rw [← sub_zero (up _ _ 1 _),← mul_zero m,← h₀,up_eq,up_eq,mul_sum,← sum_sub_distrib]
  apply dvd_sum
  intro U hu
  obtain ⟨hu,htu⟩ := mem_filter.mp hu
  have hs := mem_powerset.mp hu
  have hc := card_le_card htu
  simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.choose_one_right,← sub_mul]
  by_cases hn : b U = 0
  · simp [hn]
  have hl := hb.2 U hs hn
  by_cases hd : U.card = Fintype.card I
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (h.dvd hs hd) _) _
  by_cases he : U.card+1 = Fintype.card I
  · rw [show ((U.card-T.card:ℕ):ℤ) = m by unfold m; omega,sub_self,zero_mul]
    exact dvd_zero _
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
    (show (2:ℤ)^2 ∣ 2^(Fintype.card I-U.card) from pow_dvd_pow _ (by omega)) _) _

namespace Adjacent
variable {A : Finset X → ℤ} {L : Finset (Finset X)}

/-- An even vector with sum divisible by four pays at least eight units if
the support is nonempty. The assertion allows either sign on each entry. -/
lemma eight_cost (he : ∀ U, 2 ∣ A U) (hd : 4 ∣ ∑ U ∈ L, A U)
    (U : Finset X) (hu : U ∈ L) (hn : A U ≠ 0) :
    8 ≤ ∑ T ∈ L, (A T)^2 := by
  have hs : ∑ T ∈ L, (A T)^2 = ∑ T ∈ L.erase U, (A T)^2 + (A U)^2 :=
    (sum_erase_add _ _ hu).symm
  have hu₂ : 4 ≤ A U ^ 2 := by
    have := he U
    rcases (show A U ≤ -2 ∨ 2 ≤ A U by omega) with h|h <;> nlinarith
  rw [hs]
  by_cases hz : ∀ T ∈ L.erase U, A T = 0
  · rw [← sum_erase_add _ _ hu,sum_eq_zero hz,zero_add] at hd
    rw [sum_eq_zero (fun T ht => by rw [hz T ht]; norm_num),zero_add]
    rcases (show A U ≤ -4 ∨ 4 ≤ A U by omega) with h|h <;> nlinarith
  push Not at hz
  obtain ⟨T,ht,ht'⟩ := hz
  have ht₂ : 4 ≤ A T ^ 2 := by
    have := he T
    rcases (show A T ≤ -2 ∨ 2 ≤ A T by omega) with h|h <;> nlinarith
  have hh := single_le_sum (f := fun T => A T ^ 2) (fun _ _ => sq_nonneg _) ht
  omega

/-- When distinct nonzero entries can be separated by subsets with sum
divisible by four, a nonzero total divisible by four now costs sixteen. -/
lemma sixteen_cost (he : ∀ U, 2 ∣ A U) (hd : 4 ∣ ∑ U ∈ L, A U)
    (hn : ∑ U ∈ L, A U ≠ 0)
    (hs : ∀ U ∈ L, ∀ W ∈ L, U ≠ W → ∃ H ⊆ L, U ∈ H ∧ W ∉ H ∧ 4 ∣ ∑ T ∈ H, A T) :
    16 ≤ ∑ T ∈ L, A T ^ 2 := by
  obtain ⟨U,hu,hu'⟩ := exists_ne_zero_of_sum_ne_zero hn
  by_cases h : ∀ W ∈ L, W ≠ U → A W = 0
  · rw [sum_eq_single_of_mem U hu h] at hd
    have hl : 16 ≤ A U ^ 2 := by
      rcases (show A U ≤ -4 ∨ 4 ≤ A U by omega) with h|h <;> nlinarith
    exact hl.trans (single_le_sum (f := fun T => A T ^ 2) (fun _ _ => sq_nonneg _) hu)
  push Not at h
  obtain ⟨W,hw,hne,hw'⟩ := h
  obtain ⟨H,hh,hhU,hhW,hv⟩ := hs U hu W hw hne.symm
  have hd' : 4 ∣ ∑ T ∈ L \ H, A T := by
    rw [sum_sdiff_eq_sub hh]
    exact dvd_sub hd hv
  have h₁ := eight_cost he hv U hhU hu'
  have h₂ := eight_cost he hd' W (mem_sdiff.mpr ⟨hw,hhW⟩) hw'
  rw [← sum_sdiff hh]
  omega

variable {S V : Finset X}

lemma separator (h : ∀ T ∈ layer S 1 V, 4 ∣ up S A 1 T)
    (U) (hu : U ∈ layer S 2 V) (W) (hw : W ∈ layer S 2 V) (hne : U ≠ W) :
    ∃ H ⊆ layer S 2 V, U ∈ H ∧ W ∉ H ∧ 4 ∣ ∑ T ∈ H, A T := by
  obtain ⟨hu,hvu,hcu⟩ := mem_layer.mp hu
  obtain ⟨_,hvw,hcw⟩ := mem_layer.mp hw
  obtain ⟨x,hx,hx'⟩ := not_subset.mp
    (show ¬ U ⊆ W from fun h => hne (eq_of_subset_of_card_le h (by omega)))
  let T := insert x V
  have hvt : V ⊆ T := subset_insert _ _
  have htu : T ⊆ U := insert_subset_iff.mpr ⟨hx,hvu⟩
  have hct : T.card = V.card+1 := card_insert_of_notMem (fun h => hx' (hvw h))
  have ht : T ∈ layer S 1 V := mem_layer.mpr ⟨htu.trans hu,hvt,hct⟩
  refine ⟨layer S 1 T,?_,mem_layer.mpr ⟨hu,htu,by omega⟩,?_,h T ht⟩
  · intro Z hz
    obtain ⟨hz,htz,hcz⟩ := mem_layer.mp hz
    exact mem_layer.mpr ⟨hz,hvt.trans htz,by omega⟩
  intro hw
  exact hx' ((mem_layer.mp hw).2.1 (mem_insert_self _ _))


lemma layer_zero {S V : Finset X} {j : ℕ} (he : ∀ U, 2 ∣ A U)
    (h : up S (fun U => A U ^ 2) j V < 4) : ∀ T ∈ layer S j V, A T = 0 := by
  intro T ht
  have hs := single_le_sum (f := fun T => A T ^ 2) (fun _ _ => sq_nonneg _) ht
  have hl : A T ^ 2 < 4 := hs.trans_lt h
  have := he T
  rcases (show A T ≤ -2 ∨ A T = 0 ∨ 2 ≤ A T by omega) with h|h|h
  · nlinarith
  · exact h
  nlinarith

end Adjacent

lemma Pattern.separated_charge (h : Pattern a b 4)
    (ha : Function.Injective (Function.uncurry a))
    (hb : BitPolynomial (ground a) b (Fintype.card I)) {V : Finset X} (hv : V ∈ core a 2) :
    let S := ground a
    let A := scaled S b (Fintype.card I)
    let Z := fun U => A U ^ 2
    16 ≤ 4 * up S Z 0 V + 4 * up S Z 1 V + up S Z 2 V := by
  intro S A Z
  have he : ∀ U, 2 ∣ A U := h.even (by decide) hb
  have h₀ : 0 ≤ up S Z 0 V := nn S V A _
  have h₁ : 0 ≤ up S Z 1 V := nn S V A _
  have h₂ : 0 ≤ up S Z 2 V := nn S V A _
  by_cases hl : up S Z 0 V < 4
  swap
  · omega
  by_cases hm : up S Z 1 V < 4
  swap
  · omega
  have hz : up S A 0 V = 0 := sum_eq_zero (layer_zero he hl)
  have hz' : up S A 1 V = 0 := sum_eq_zero (layer_zero he hm)
  have hr : 8 ∣ up S A 2 V - 4 := by
    have hh := h.second ha hb hv
    dsimp only at hh
    rw [hz,hz',mul_zero,mul_zero,zero_add,zero_add] at hh
    exact hh
  have hs (T) (ht : T ∈ layer S 1 V) : 4 ∣ up S A 1 T :=
    h.zero_parent hb _ (by
      have := (mem_filter.mp hv).2.2
      have := (mem_layer.mp ht).2.2
      omega) (layer_zero he hm T ht)
  have hc : 16 ≤ up S Z 2 V := sixteen_cost he (show 4 ∣ up S A 2 V by omega)
    (show up S A 2 V ≠ 0 by omega) (separator hs)
  omega


end LogRank.Transversal
