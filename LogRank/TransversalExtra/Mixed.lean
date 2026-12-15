module

public import LogRank.TransversalExtra.Spec
public import LogRank.TransversalExtra.Twenty
public import LogRank.TransversalExtra.Modulo
public import LogRank.TransversalParity.Fifteen

/-!
# A ratio obstruction for arbitrary nonzero transversal coefficients
-/

@[expose] public section
noncomputable section
namespace LogRank.Transversal
open Finset
open scoped Classical

variable {I X : Type}

open Triple

lemma mixed_valuation [Fintype I] [Nonempty I] {a : I → Fin 3 → X}
    (hd : Fintype.card I ≤ 16) (ha : Function.Injective (Function.uncurry a))
    {b : Finset X → ℤ} (h : BitPolynomial (ground a) b (Fintype.card I))
    (he : ∀ U ⊆ ground a, U.card = Fintype.card I →
      (¬ ∃ x : I → Fin 3, U = word a x) → (8 : ℤ) ∣ b U)
    (hn : ∀ x, b (word a x) ≠ 0) :
    ∃ x y : I → Fin 3, ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3 ∧
      (2:ℤ)^k ∣ b (word a x) ∧ ¬ (2:ℤ)^k ∣ b (word a y) := by
  by_contra hh
  have same (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 3) (x : I → Fin 3)
      (hx : (2:ℤ)^k ∣ b (word a x)) (y : I → Fin 3) : (2:ℤ)^k ∣ b (word a y) :=
    by_contra fun hy => hh ⟨x,y,k,hk,hk',hx,hy⟩
  obtain ⟨x,hx⟩ := odd_obstruction a ha b h
    (fun U hu hc hh => by have := he U hu hc hh; omega)
  have h₂ (y) : (2:ℤ) ∣ b (word a y) := same 1 (by decide) (by decide) x hx y
  have h₄ : ∃ x, (4:ℤ) ∣ b (word a x) := by
    by_contra! hz
    refine modulo_four_twenty a (by omega) ha b h ?_
    intro U hu hc
    split
    · rename_i hs
      obtain ⟨y,rfl⟩ := hs
      have := h₂ y
      have := hz y
      omega
    rename_i hs
    have := he U hu hc hs
    omega
  obtain ⟨x,hx⟩ := h₄
  have h₄ (y) : (4:ℤ) ∣ b (word a y) := same 2 (by decide) (by decide) x hx y
  have h₈ : ∃ x, (8:ℤ) ∣ b (word a x) := by
    by_contra! hz
    refine modulo_eight_sixteen a hd ha b h ?_
    intro U hu hc
    split
    · rename_i hs
      obtain ⟨y,rfl⟩ := hs
      have := h₄ y
      have := hz y
      omega
    rename_i hs
    have := he U hu hc hs
    omega
  obtain ⟨x,hx⟩ := h₈
  have h₈ (y) : (8:ℤ) ∣ b (word a y) := same 3 (by decide) (by decide) x hx y
  have hb (U) (hu : U ∈ full a) : (8:ℤ)^2 ≤ b U ^ 2 := by
    obtain ⟨y,_,rfl⟩ := mem_image.mp hu
    have := hn y
    have := h₈ y
    rcases (show b (word a y) ≤ -8 ∨ 8 ≤ b (word a y) by omega) with h|h <;> nlinarith
  have hk := split_budget ha h hb
  have hn' : 0 ≤ Adjacent.mass (ground a) (Fintype.card I)
      (Energy.scaled (ground a) b (Fintype.card I)) := sum_nonneg fun _ _ => sq_nonneg _
  have hm : (4:ℤ)^(Fintype.card I-1) < 3^Fintype.card I * 25 := by
    by_cases hl : Fintype.card I ≤ 15
    · exact small_magnitude Fintype.card_pos hl
    rw [show Fintype.card I = 16 by omega]
    norm_num
  have hh' : (0:ℤ) ≤ 3^Fintype.card I := by positivity
  norm_num at hk
  omega


theorem mixed_sixteen : MixedSixteen := by
  intro I X _ _ a hd ha c lo hi hv hc he hn
  obtain ⟨b,r,h,hr,hs⟩ := to_bits hv hc
  have hp : 1 ≤ Fintype.card I := Fintype.card_pos
  have hscale (x) : r * (b (word a x) : ℝ) = c (word a x) :=
    hs _ (word_sub _ _) (card_pos.mp (by rw [word_card ha]; exact hp))
  have he' (U) (hU : U ⊆ ground a) (hcard : U.card = Fintype.card I)
      (nh : ¬ ∃ x : I → Fin 3, U = word a x) : (8:ℤ) ∣ b U := by
    have hz : c U = 0 := by_contra (fun hn' => nh (he _ hU hn' hcard))
    have heq := hs U hU (card_pos.mp (by omega))
    rw [hz] at heq
    have hz' : b U = 0 := by exact_mod_cast (mul_eq_zero.mp heq).resolve_left hr
    simp [hz']
  have hn' (x) : b (word a x) ≠ 0 := by
    intro hz
    exact hn x (by rw [← hscale,hz]; simp)
  obtain ⟨x,y,k,_,_,hx,hy⟩ := mixed_valuation hd ha h he' hn'
  refine ⟨x,y,?_⟩
  intro p q _ hq hh
  have hq' : IsCoprime (2:ℤ) q := by
    obtain ⟨z,hz⟩ := hq
    exact ⟨-z,1,by rw [hz]; ring⟩
  rw [← hscale,← hscale,mul_left_comm _ r,mul_left_comm (q:ℝ) r] at hh
  have hm : p * b (word a x) = q * b (word a y) := by
    exact_mod_cast mul_left_cancel₀ hr hh
  apply hy
  apply hq'.pow_left.dvd_of_dvd_mul_left
  rw [← hm]
  exact dvd_mul_of_dvd_right hx _

theorem equal_sixteen : EqualSixteen := by
  intro I X _ _ a hd ha c lo hi hv hc he
  rintro ⟨t,ht,hh⟩
  have hn (x) : c (word a x) ≠ 0 := abs_pos.mp ((hh x).symm ▸ ht)
  obtain ⟨x,y,hxy⟩ := mixed_sixteen a hd ha c lo hi hv hc he hn
  rcases abs_eq_abs.mp ((hh x).trans (hh y).symm) with hm|hm
  · exact hxy 1 1 odd_one odd_one (by simp [hm])
  exact hxy 1 (-1) odd_one odd_neg_one (by simp [hm])

#print axioms mixed_valuation
#print axioms mixed_sixteen
#print axioms equal_sixteen

end LogRank.Transversal
