module
public import LogRank.BinaryPencil.CollisionSpec
public import LogRank.BinaryPencil.Rank

/-! Any active pair in a sign expansion has a distinct unordered pair with the same binary sum. -/
@[expose] public section
noncomputable section
namespace LogRank.BinaryPencil
open Finset
open scoped Classical Pointwise

variable {I U : Type} [Fintype I] [Fintype U]


lemma square_phase (a : F) : phase a ^ 2 = 1 := by
  unfold phase
  split <;> norm_num

lemma walsh_zero {w : U → F} (hw : w ≠ 0) :
    ∑ x : U → F, phase (x ⬝ᵥ w) = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have e := Equiv.sum_comp (Equiv.addRight (unit i)) (fun x => phase (x ⬝ᵥ w))
  have h (x : U → F) : phase (Equiv.addRight (unit i) x ⬝ᵥ w) = -phase (x ⬝ᵥ w) := by
    change phase ((x + unit i) ⬝ᵥ w) = _
    rw [add_dotProduct,unit,single_dotProduct,one_mul,phase_add]
    simp [phase,hi]
  simp only [h,sum_neg_distrib] at e
  linarith

lemma walsh_three (u v w : U → F) (a b : ℝ) :
    ∑ x : U → F, (a * phase (x ⬝ᵥ u)) * (b * phase (x ⬝ᵥ v)) * phase (x ⬝ᵥ w) =
      (if u + v = w then a*b else 0) * (Fintype.card (U → F) : ℝ) := by
  have he (x : U → F) :
      (a * phase (x ⬝ᵥ u)) * (b * phase (x ⬝ᵥ v)) * phase (x ⬝ᵥ w) =
        a*b * phase (x ⬝ᵥ (u+v+w)) := by
    simp only [dotProduct_add,phase_add]
    ring
  simp_rw [he]
  rw [← mul_sum]
  have hz : u+v+w = 0 ↔ u+v = w := by
    rw [add_eq_zero_iff_eq_neg,show -w = w from funext fun i => ZMod.neg_eq_self_mod_two (w i)]
  by_cases h : u+v = w
  · rw [ite_eq_left h,hz.mpr h]
    simp [phase]
  rw [ite_eq_right h,walsh_zero (mt hz.mp h),mul_zero,zero_mul]

lemma walsh_convolution (P : I → U → F) (a : I → ℝ)
    (h : ∀ x : U → F, (∑ i, a i * phase (x ⬝ᵥ P i))^2 = 1)
    {w : U → F} (hw : w ≠ 0) :
    (∑ i, ∑ j, if P i + P j = w then a i * a j else 0) = 0 := by
  let N := (Fintype.card (U → F) : ℝ)
  have hn : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have he : ∑ x : U → F, (∑ i, a i * phase (x ⬝ᵥ P i))^2 * phase (x ⬝ᵥ w) = 0 := by
    simpa only [h,one_mul] using walsh_zero hw
  apply (mul_eq_zero.mp (show (∑ i, ∑ j, if P i + P j = w then a i * a j else 0) * N = 0
    from ?_)).resolve_right hn
  refine Eq.trans ?_ he
  let B (i j : I) (x : U → F) := (a i * phase (x ⬝ᵥ P i)) *
    (a j * phase (x ⬝ᵥ P j)) * phase (x ⬝ᵥ w)
  calc
    _ = ∑ i, ∑ j, ∑ x : U → F, B i j x := by
      simp_rw [sum_mul]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
        (walsh_three _ _ _ _ _).symm
    _ = ∑ i, ∑ x : U → F, ∑ j, B i j x :=
      sum_congr rfl fun i _ => sum_comm
    _ = ∑ x : U → F, ∑ i, ∑ j, B i j x := sum_comm
    _ = _ := by
      refine sum_congr rfl fun x _ => ?_
      rw [pow_two,sum_mul_sum]
      simp only [B,sum_mul]

theorem pair_collision (P : I → U → F) (a : I → ℝ)
    (h : ∀ x : U → F, (∑ i, a i * phase (x ⬝ᵥ P i))^2 = 1)
    {i j : I} (hne : i ≠ j) (hi : a i ≠ 0) (hj : a j ≠ 0) :
    ∃ p q, ¬ Same i j p q ∧ P i + P j = P p + P q := by
  by_cases hz : P i + P j = 0
  · refine ⟨i,i,by simp [Same,hne.symm],?_⟩
    rw [hz]
    exact funext fun u => (CharTwo.add_self_eq_zero (P i u)).symm
  have he := walsh_convolution P a h hz
  by_contra! hc
  have ht (p q : I) :
      (if P p + P q = P i + P j then a p * a q else 0) =
        (if q = j then if p = i then a i * a j else 0 else 0) +
        (if q = i then if p = j then a j * a i else 0 else 0) := by
    by_cases h₀ : Same i j p q
    · rcases h₀ with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · simp [hne]
      simp [hne.symm,add_comm]
    rw [ite_eq_right (Ne.symm (hc p q h₀))]
    simp only [Same] at h₀
    split_ifs <;> grind
  simp_rw [ht] at he
  simp only [sum_add_distrib,Fintype.sum_ite_eq'] at he
  have ha : a i * a j = 0 := by linarith
  exact mul_ne_zero hi hj ha

end LogRank.BinaryPencil
