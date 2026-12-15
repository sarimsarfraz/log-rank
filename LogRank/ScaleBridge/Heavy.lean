module
public import LogRank.ScaleSpec

/-! A heaviest labelled leaf works under every joint input law. -/
@[expose] public section
noncomputable section
namespace LogRank.Protocol
open Finset Real
open scoped Classical

variable {X Y Z : Type} {f : X → Y → Bool} {d : ℕ}

lemma heavier (μ : Z → ℝ) (S : Finset Z) (q : Z → Bool) :
    ∃ b, (∑ z ∈ S, μ z) ≤ (∑ z ∈ S.filter (fun z => q z = b), μ z) * 2 := by
  have h := sum_filter_add_sum_filter_not S (fun z => q z = true) μ
  simp only [Bool.not_eq_true] at h
  by_contra! hn
  linarith only [h,hn true,hn false]

/-- Follow a heavier child without assuming the two inputs are independent. -/
theorem heavy (h : Protocol f d) (μ : X × Y → ℝ) (hm : ∀ z, 0 ≤ μ z)
    (S : Finset X) (T : Finset Y) :
    ∃ U ⊆ S, ∃ W ⊆ T, ∃ b : Bool, (∀ x ∈ U, ∀ y ∈ W, f x y = b) ∧
      (∑ z ∈ S ×ˢ T, μ z) ≤ (∑ z ∈ U ×ˢ W, μ z) * 2^d := by
  induction h generalizing S T with
  | leaf b n =>
    exact ⟨S,Subset.rfl,T,Subset.rfl,b,fun _ _ _ _ => rfl,
      le_mul_of_one_le_right (sum_nonneg fun i _ => hm i) (one_le_pow₀ (by norm_num))⟩
  | alice q F n _ ih =>
    obtain ⟨a,ha⟩ := heavier μ (S ×ˢ T) fun z => q z.1
    have e : (S ×ˢ T).filter (fun z => q z.1 = a) =
        (S.filter (fun x => q x = a)) ×ˢ T := by ext; simp; tauto
    rw [e] at ha
    obtain ⟨U,hu,W,hw,b,hf,hc⟩ := ih a (S.filter (fun x => q x = a)) T
    refine ⟨U,hu.trans (filter_subset _ _),W,hw,b,?_,?_⟩
    · intro x hx y hy
      change F (q x) x y = b
      rw [(mem_filter.mp (hu hx)).2]
      exact hf x hx y hy
    · rw [pow_succ,← mul_assoc]
      exact ha.trans (mul_le_mul_of_nonneg_right hc (by norm_num))
  | bob q F n _ ih =>
    obtain ⟨a,ha⟩ := heavier μ (S ×ˢ T) fun z => q z.2
    have e : (S ×ˢ T).filter (fun z => q z.2 = a) =
        S ×ˢ (T.filter (fun y => q y = a)) := by ext; simp [and_assoc]
    rw [e] at ha
    obtain ⟨U,hu,W,hw,b,hf,hc⟩ := ih a S (T.filter (fun y => q y = a))
    refine ⟨U,hu,W,hw.trans (filter_subset _ _),b,?_,?_⟩
    · intro x hx y hy
      change F (q y) x y = b
      rw [(mem_filter.mp (hw hy)).2]
      exact hf x hx y hy
    · rw [pow_succ,← mul_assoc]
      exact ha.trans (mul_le_mul_of_nonneg_right hc (by norm_num))

theorem joint [Fintype X] [Fintype Y] {B : ℝ} (h : Protocol f d) (hd : (d:ℝ) ≤ B) :
    JointRectangle f B := by
  intro μ hm hμ
  obtain ⟨S,_,T,_,b,hf,hc⟩ := h.heavy μ hm univ univ
  rw [univ_product_univ,hμ] at hc
  refine ⟨S,T,b,hf,(rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (neg_le_neg hd)).trans ?_⟩
  rw [rpow_neg (by norm_num : (0:ℝ) ≤ 2),rpow_natCast,← one_div,div_le_iff₀ (by positivity)]
  exact hc

end LogRank.Protocol
