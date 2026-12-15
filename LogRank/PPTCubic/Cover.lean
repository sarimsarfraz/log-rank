module
public import LogRank.PPTCubic.Separated

/-!
# Summation over all scales without a minimum separation parameter
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Cubic
open Packing Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X I : Type} [Fintype I]
  {u : X → I → ℝ} {T : Mat (I × I)} {B R : ℝ}

lemma cover_cost (hu : ∀ x, UnitVec (u x)) (S : Finset X)
    {a b : ℝ} (hP : ∀ P ⊆ S,
      (∀ x ∈ P, ∀ y ∈ P, x ≠ y → R^2/16 ≤ gap (u x) (u y)) →
      log P.card ≤ a)
    (hC : ∀ C ⊆ S, (∀ x ∈ C, ∀ y ∈ C, gap (u x) (u y) ≤ (R/2)^2) →
      (C.card:ℝ) ≤ exp b) : (S.card:ℝ) ≤ exp (a+b) := by
  obtain ⟨P,hp,hs,hcov⟩ := nets u S (R^2/16) (by positivity) hu
  let C (y : X) := S.filter fun x => gap (u x) (u y) ≤ R^2/16
  have he : S ⊆ P.biUnion C := by
    intro x hx
    obtain ⟨y,hy,hy'⟩ := hcov x hx
    exact mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨hx,hy'⟩⟩
  have h' (y : X) : ((C y).card:ℝ) ≤ exp b := by
    apply hC _ (filter_subset _ _)
    intro i hi j hj
    have hi' := (mem_filter.mp hi).2
    have hj' := (mem_filter.mp hj).2
    linarith only [hi',hj',gap_triangle (hu i) (hu j) (hu y)]
  calc
    _ ≤ ((∑ y ∈ P, (C y).card : ℕ):ℝ) :=
      Nat.cast_le.mpr ((card_le_card he).trans card_biUnion_le)
    _ ≤ ∑ _y ∈ P, exp b := by rw [Nat.cast_sum]; exact sum_le_sum fun y _ => h' y
    _ ≤ exp a * exp b := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (exp_of_log_card (hP P hp hs)) (exp_pos _).le
    _ = _ := (exp_add _ _).symm

def tax (I : Type) [Fintype I] (B : ℝ) :=
  2^32 * B^2 * log (Fintype.card (Option I))^2

lemma tax_nn (I : Type) [Fintype I] (B : ℝ) : 0 ≤ tax I B := by unfold tax; positivity

lemma small_cover (h : Witness u T B) (hp : 0 < B)
    (hd : ∀ x y, x ≠ y → 0 < gap (u x) (u y))
    (S : Finset X) (hr : R ≤ 1/2) (hR : 0 ≤ R)
    (hS : ∀ x ∈ S, ∀ y ∈ S, gap (u x) (u y) ≤ R^2) :
    (S.card:ℝ) ≤ exp (2 * tax I B * R^2) := by
  induction S using Finset.strongInductionOn generalizing R with
  | _ S ih =>
    have ht := tax_nn I B
    by_cases hn : S.card ≤ 1
    · exact (Nat.cast_le_one.mpr hn).trans (one_le_exp_iff.mpr (by positivity))
    rw [card_le_one] at hn
    push Not at hn
    obtain ⟨x,hx,y,hy,hxy⟩ := hn
    obtain ⟨⟨v,w⟩,he,hm⟩ := exists_max_image (S ×ˢ S)
      (fun z => gap (u z.1) (u z.2)) ⟨(x,y),mem_product.mpr ⟨hx,hy⟩⟩
    obtain ⟨hv,hw⟩ := mem_product.mp he
    have hg : 0 < gap (u v) (u w) := (hd x y hxy).trans_le
      (hm (x,y) (mem_product.mpr ⟨hx,hy⟩))
    let r := √(gap (u v) (u w))
    have h₁ : 0 < r := sqrt_pos_of_pos hg
    have h₂ : r^2 = gap (u v) (u w) := sq_sqrt hg.le
    have h₃ : r ≤ R := (sqrt_le_iff.mpr ⟨hR,hS v hv w hw⟩)
    have h₄ : r^2 ≤ R^2 := pow_le_pow_left₀ h₁.le h₃ 2
    have hP (P) (hP : P ⊆ S)
        (hs : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → r^2/16 ≤ gap (u i) (u j)) :
        log P.card ≤ tax I B * r^2 := by
      have hu (i : ↥P) : gap (u i.val) (u v) ≤ r^2 :=
        (hm (i.val,v) (mem_product.mpr ⟨hP i.property,hv⟩)).trans_eq h₂.symm
      have hh := small (h.precomp (fun i : ↥P => i.val)) hp h₁ (h₃.trans hr)
        (h.unit v) (h.fix v) hu (fun i j h' =>
          hs _ i.property _ j.property (fun e => h' (Subtype.ext e))) (h.bound v)
      rw [Fintype.card_coe] at hh
      exact hh.trans_eq (by unfold tax; ring)
    have hC (C) (hC : C ⊆ S)
        (hc : ∀ i ∈ C, ∀ j ∈ C, gap (u i) (u j) ≤ (r/2)^2) :
        (C.card:ℝ) ≤ exp (2 * tax I B * (r/2)^2) := by
      have he : C ⊂ S := by
        refine ⟨hC,fun he => ?_⟩
        have h := hc v (he hv) w (he hw)
        linarith only [hg,h,h₂]
      exact ih C he (by linarith only [h₃,hr]) (by positivity) hc
    refine (cover_cost h.unit S hP hC).trans (exp_le_exp.mpr ?_)
    nlinarith only [mul_le_mul_of_nonneg_left h₄ ht,
      mul_nonneg ht (sq_nonneg r)]

variable [Fintype X]

lemma large_tax (I : Type) [Fintype I] (B : ℝ) :
    2^18 * B^2 * log (Fintype.card I)^2 ≤ tax I B := by
  by_cases hz : Fintype.card I = 0
  · rw [hz,Nat.cast_zero,log_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact tax_nn _ _
  have hl : (1:ℝ) ≤ Fintype.card I := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hz)
  have hh := log_nonneg hl
  have he : log (Fintype.card I) ≤ log (Fintype.card (Option I)) := by
    rw [Fintype.card_option,Nat.cast_add,Nat.cast_one]
    exact log_le_log (by positivity) (le_add_of_nonneg_right zero_le_one)
  unfold tax
  gcongr <;> norm_num

/-- Cardinality of an arbitrary projectively distinct family. -/
theorem packing (h : Witness u T B) (hp : 0 < B)
    (hd : ∀ x y, x ≠ y → 0 < gap (u x) (u y)) :
    log (Fintype.card X) ≤ 2 * tax I B := by
  have ht := tax_nn I B
  have hP (P : Finset X) (_ : P ⊆ univ)
      (hs : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → (1:ℝ)^2/16 ≤ gap (u i) (u j)) :
      log P.card ≤ tax I B := by
    have hh := large (h.precomp (fun i : ↥P => i.val)) hp
      fun i j h' => by simpa using hs _ i.property _ j.property (fun e => h' (Subtype.ext e))
    rw [Fintype.card_coe] at hh
    exact hh.trans (large_tax _ _)
  have hC (C : Finset X) (_ : C ⊆ univ)
      (hc : ∀ i ∈ C, ∀ j ∈ C, gap (u i) (u j) ≤ (1/2:ℝ)^2) :
      (C.card:ℝ) ≤ exp (tax I B) :=
    (small_cover h hp hd C le_rfl (by norm_num) hc).trans
      (exp_le_exp.mpr (by linarith only [ht]))
  have he := cover_cost h.unit univ hP hC
  rw [card_univ,← two_mul] at he
  by_cases hz : Fintype.card X = 0
  · rw [hz,Nat.cast_zero,log_zero]; positivity
  simpa only [log_exp] using log_le_log (by positivity) he

end LogRank.PPT.Cubic
