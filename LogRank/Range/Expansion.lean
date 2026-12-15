module

public import LogRank.RangeSpec
public import LogRank.Fourier

/-!
# Interpolation via short character expansions

The auxiliary index of an expansion may repeat a character. Multiplication
uses the Cartesian product of two index sets, so no grouping is necessary.
-/
@[expose] public section
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace LogRank
variable {G : Type} [AddCommGroup G] [Fintype G]

lemma complex_inversion (f : G → ℂ) (x : G) :
    f x = ∑ s : AddChar G ℂ, complexCoeff f s * s x := by
  have he (s : AddChar G ℂ) (y : G) :
      f y * conj (s y) * s x = f y * s (x - y) := by
    rw [AddChar.map_sub_eq_div, div_eq_mul_inv, AddChar.inv_apply_eq_conj]
    ring
  simp_rw [complexCoeff, div_mul_eq_mul_div, sum_mul, he]
  rw [← sum_div, sum_comm]
  simp_rw [← mul_sum, AddChar.sum_apply_eq_ite, sub_eq_zero]
  simp [mul_ite, Fintype.card_ne_zero]

namespace Range

def Short (f : G → ℂ) (n : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I), Fintype.card I ≤ n ∧
    ∃ (c : I → ℂ) (χ : I → AddChar G ℂ), ∀ x, f x = ∑ i, c i * χ i x

variable {n m : ℕ} {f g : G → ℂ}

lemma short_full (f : G → ℂ) : Short f (complexSparsity f) := by
  let S := univ.filter fun s => complexCoeff f s ≠ 0
  refine ⟨S, inferInstance, (Fintype.card_coe S).le, fun s => complexCoeff f s,
    fun s => (s : AddChar G ℂ), fun x => ?_⟩
  rw [complex_inversion f x, ← Finset.sum_subtype S (fun _ => Iff.rfl)
    (fun s => complexCoeff f s * s x)]
  unfold S
  exact (sum_filter_of_ne fun _ _ h => left_ne_zero_of_mul h).symm

omit [Fintype G] in
lemma short_const (z : ℂ) : Short (fun _ : G => z) 1 := by
  refine ⟨Unit, inferInstance, by simp, fun _ => z, fun _ => 0, fun x => ?_⟩
  simp

omit [Fintype G] in
lemma Short.add (hf : Short f n) (hg : Short g m) : Short (fun x => f x + g x) (n + m) := by
  obtain ⟨I, _, hI, a, s, ha⟩ := hf
  obtain ⟨J, _, hJ, b, t, hb⟩ := hg
  exact ⟨I ⊕ J, inferInstance, by rw [Fintype.card_sum]; omega,
    Sum.elim a b, Sum.elim s t, fun x => by simp [ha, hb, Fintype.sum_sum_type]⟩

omit [Fintype G] in
lemma Short.scale (hf : Short f n) (z : ℂ) : Short (fun x => z * f x) n := by
  obtain ⟨I, _, hi, a, s, ha⟩ := hf
  exact ⟨I, inferInstance, hi, fun i => z * a i, s,
    fun x => by simp_rw [ha, mul_sum, mul_assoc]⟩

omit [Fintype G] in
lemma Short.mul (hf : Short f n) (hg : Short g m) : Short (fun x => f x * g x) (n * m) := by
  obtain ⟨I, _, hI, a, s, ha⟩ := hf
  obtain ⟨J, _, hJ, b, t, hb⟩ := hg
  refine ⟨I × J, inferInstance, by rw [Fintype.card_prod]; exact Nat.mul_le_mul hI hJ,
    fun p => a p.1 * b p.2, fun p => s p.1 + t p.2, fun x => ?_⟩
  simp only
  rw [ha, hb, sum_mul, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by rw [AddChar.add_apply]; ring

lemma Short.bound (hf : Short f n) : complexSparsity f ≤ n := by
  obtain ⟨I, _, hi, a, s, ha⟩ := hf
  refine le_trans (card_le_card (t := univ.image s) ?_) ((card_image_le.trans (by simpa)))
  intro t ht
  by_contra hn
  have hne (i) : s i ≠ t := fun he => hn (mem_image.mpr ⟨i, mem_univ _, he⟩)
  apply (mem_filter.mp ht).2
  simp_rw [complexCoeff, ha, sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum, char_orthogonal]
  simp [hne]

lemma short_product (f : G → ℂ) (v : ℂ) (S : Finset ℂ) :
    Short (fun x => ∏ z ∈ S, (v - z)⁻¹ * (f x - z))
      ((complexSparsity f + 1) ^ S.card) := by
  induction S using Finset.induction_on with
  | empty => simpa using (short_const (G := G) 1)
  | @insert z S hz ih =>
    simp_rw [prod_insert hz, card_insert_of_notMem hz, pow_succ', sub_eq_add_neg (f _) z]
    exact (((short_full f).add (short_const (-z))).scale ((v - z)⁻¹)).mul ih

def levelSet (f : G → ℂ) (v : ℂ) (x : G) : Bool := decide (f x = v)

theorem levelSet_bound (f : G → ℂ) (v : ℂ) (b : ℕ) (hb : (univ.image f).card ≤ b) :
    sparsity (levelSet f v) ≤ (complexSparsity f + 1) ^ b + 1 := by
  let T := (univ.image f).erase v
  have he : (fun x => (sign (levelSet f v x) : ℂ)) =
      fun x => 2 * (∏ z ∈ T, (v - z)⁻¹ * (f x - z)) + (-1) := by
    funext x
    by_cases h : f x = v
    · have hone : (∏ z ∈ T, (v - z)⁻¹ * (f x - z)) = 1 := by
        refine prod_eq_one fun z hz => ?_
        rw [h]
        exact inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm (mem_erase.mp hz).1))
      rw [hone]
      norm_num [levelSet, sign, h]
    · have hm : f x ∈ T := mem_erase.mpr ⟨h, mem_image_of_mem _ (mem_univ _)⟩
      rw [prod_eq_zero hm (by simp)]
      norm_num [levelSet, sign, h]
  change complexSparsity (fun x => (sign (levelSet f v x) : ℂ)) ≤ _
  rw [he]
  refine (((short_product f v T).scale 2).add (short_const (-1))).bound.trans ?_
  exact Nat.add_le_add_right (Nat.pow_le_pow_right (by omega) (card_erase_le.trans hb)) 1

end Range
end LogRank
