module

public import LogRank.TransversalParity.Distance

/-!
# Arbitrary signs at equal magnitude through degree nine
-/

@[expose] public section
noncomputable section
namespace LogRank.Transversal
open Finset
open scoped Classical

variable {I X : Type}

open Triple

/-- Dividing by a common scalar gives integral coefficients at every
nonempty set. This also preserves equality of absolute values. -/
theorem to_bits {S : Finset X} {c : Finset X → ℝ} {lo hi : ℝ} {d : ℕ}
    (hv : ∀ Z ⊆ S, value c Z = lo ∨ value c Z = hi)
    (hd : ∀ U ⊆ S, c U ≠ 0 → U.card ≤ d) :
    ∃ (b : Finset X → ℤ) (r : ℝ), BitPolynomial S b d ∧ r ≠ 0 ∧
      ∀ U ⊆ S, U.Nonempty → r * (b U:ℝ) = c U := by
  let r := if hi = lo then 1 else hi - lo
  have hr : r ≠ 0 := by by_cases h : hi = lo <;> simp [r,h,sub_eq_zero]
  let v (Z : Finset X) : ℤ := if value c Z = lo then 0 else 1
  have he (Z) (hz : Z ⊆ S) : r * (v Z:ℝ) = value c Z - lo := by
    rcases hv Z hz with h|h
    · simp [v,h]
    by_cases he : hi = lo <;> simp [v,h,r,he]
  let b (U : Finset X) := ∑ Z ∈ U.powerset, (-1:ℤ)^(U \ Z).card * v Z
  have hs (U) (hu : U ⊆ S) : r * (b U:ℝ) = c U - if (∅ : Finset X) = U then lo else 0 := by
    have hc : diff U (fun _ => lo) = if (∅ : Finset X) = U then lo else 0 := by
      simpa using diff_monomial (empty_subset U) lo
    rw [← hc,← diff_value U c]
    unfold b diff
    simp only [Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]
    rw [mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun Z hz => by
      rw [mul_left_comm,he Z ((mem_powerset.mp hz).trans hu),mul_sub]
  have hU (U) (hu : U ⊆ S) (hn : U.Nonempty) : r * (b U:ℝ) = c U := by
    simpa [Ne.symm hn.ne_empty] using hs U hu
  refine ⟨b,r,⟨?_,?_⟩,hr,hU⟩
  · intro Z hz
    have hZ : ∑ U ∈ Z.powerset, b U = v Z := by
      apply Int.cast_injective (α := ℝ)
      apply mul_left_cancel₀ hr
      rw [Int.cast_sum,mul_sum,he Z hz]
      calc
        _ = ∑ U ∈ Z.powerset, (c U - if (∅ : Finset X) = U then lo else 0) :=
          sum_congr rfl fun U hu => hs U ((mem_powerset.mp hu).trans hz)
        _ = value c Z - lo := by simp [sum_sub_distrib,value]
    rw [hZ]
    unfold v
    split <;> simp
  intro U hu hb
  rcases U.eq_empty_or_nonempty with rfl|hn
  · exact Nat.zero_le _
  exact hd U hu (by rw [← hU _ hu hn]; simp [hr,hb])

lemma nine_small {d : ℕ} (h : 1 ≤ d) (hd : d ≤ 9) :
    4^(d-1) < 4 * 3^d := by
  rcases (show d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨
      d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

/-- With at most nine triples there must be both an even and an odd
coefficient among the transversals if they are the only top terms and
all occur. -/
lemma mixed_parity [Fintype I] [Nonempty I] {a : I → Fin 3 → X}
    (hd : Fintype.card I ≤ 9) (ha : Function.Injective (Function.uncurry a))
    {b : Finset X → ℤ} (h : BitPolynomial (ground a) b (Fintype.card I))
    (he : ∀ U ⊆ ground a, U.card = Fintype.card I →
      (¬ ∃ x : I → Fin 3, U = word a x) → (2 : ℤ) ∣ b U)
    (hn : ∀ x, b (word a x) ≠ 0) :
    ∃ x y : I → Fin 3, (2:ℤ) ∣ b (word a x) ∧ ¬ (2:ℤ) ∣ b (word a y) := by
  obtain ⟨x,hx⟩ := odd_obstruction a ha b h he
  by_contra hh
  let d := Fintype.card I
  let E := oddTerms (ground a) b d
  let M := ((ground a).powersetCard d).filter fun U => b U ≠ 0
  have hs : full a ⊆ M \ E := by
    intro U hu
    obtain ⟨y,_,rfl⟩ := mem_image.mp hu
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨word_sub a y,word_card ha y⟩,hn y⟩,fun he => hh ⟨x,y,hx,(mem_filter.mp he).2⟩⟩
  have hp : 1 ≤ d := Fintype.card_pos
  have hk : 4*(full a).card ≤ 4^(d-1) :=
    (Nat.mul_le_mul_left 4 (card_le_card hs)).trans
      ((Nat.le_add_left ..).trans (parity_bound _ _ _ hp h))
  rw [full_card ha] at hk
  exact (nine_small hp hd).not_ge hk

theorem equal_nine : EqualNine := by
  intro I X _ _ a hd ha c lo hi hv hc he
  rintro ⟨t,ht,hh⟩
  obtain ⟨b,r,h,hr,hs⟩ := to_bits hv hc
  have hp : 1 ≤ Fintype.card I := Fintype.card_pos
  have hk (x : I → Fin 3) : |r| * |(b (word a x):ℝ)| = t := by
    rw [← abs_mul,hs _ (word_sub _ _) (card_pos.mp (by rw [word_card ha]; exact hp)),hh]
  have he' (U) (hU : U ⊆ ground a) (hcard : U.card = Fintype.card I)
      (hn : ¬ ∃ x : I → Fin 3, U = word a x) : (2:ℤ) ∣ b U := by
    have hz : c U = 0 := by_contra (fun hn' => hn (he _ hU hn' hcard))
    have heq := hs U hU (card_pos.mp (by omega))
    rw [hz] at heq
    have hu : b U = 0 := by exact_mod_cast (mul_eq_zero.mp heq).resolve_left hr
    simp [hu]
  have hn (x) : b (word a x) ≠ 0 := by
    intro hn
    have ht' := hk x
    simp [hn] at ht'
    exact ht.ne ht'
  obtain ⟨x,y,hx,hy⟩ := mixed_parity hd ha h he' hn
  have heq : |(b (word a x):ℝ)| = |(b (word a y):ℝ)| :=
    mul_left_cancel₀ (abs_ne_zero.mpr hr) ((hk x).trans (hk y).symm)
  have hez : |b (word a x)| = |b (word a y)| := by exact_mod_cast heq
  rcases abs_eq_abs.mp hez with he|he
  · exact hy (he ▸ hx)
  · rw [he] at hx
    exact hy (dvd_neg.mp hx)

#print axioms mixed_parity
#print axioms equal_nine

end LogRank.Transversal
