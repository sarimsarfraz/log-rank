module
public import LogRank.Ordered.DetCost

/-! A low-rank nonnegative detector for all witnesses on an interval. -/
@[expose] public section
noncomputable section
namespace LogRank.Ordered
open Finset
open scoped Classical

variable {X Y Z W : Type} {S A U : Finset X} {T B V : Finset Y}
  {a b c d k l m n r t : ℕ} {E : Type} [AddCommGroup E] {s : ℕ → X → Y → E}

open TwoThirds

variable {w : Test E}

theorem PolynomialTest.detects [Fintype X] [Fintype Y] [Module ℝ E]
    (hw : PolynomialTest w) (hs : VectorSteps s m c) (hd : size m c ≤ d)
    (hShift : ∀ k z a, w k (fun i => z i - a) ↔ w k z) : Detects w s m d := by
  intro k hk hkd l r hl hr
  obtain ⟨t,ht,hp⟩ := hw k hk
  let I := Times l r k
  let W := univ.image (fun a : I × X × Y => record s l a.1 a.2.1 a.2.2)
  obtain ⟨p,h⟩ := common W t
  let g (τ : I) (x : X) (y : Y) := (evaluated p (record s l τ x y)).det
  have hg (τ : I) : Factors (g τ) (detCost k t d) := hs.det hd hl hr p τ
  refine ⟨fun x y => ∑ τ : I, g τ x y ^ 2,?_,?_,?_⟩
  · have hh := Factors.total univ (fun τ x y => g τ x y * g τ x y)
      (fun τ _ => (hg τ).mul (hg τ))
    rw [card_univ] at hh
    simp only [sq]
    exact hh.relax (expansion_bound hd hr (by omega) hkd ht)
  · exact fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  intro x y
  have he (τ : I) : w k (fun i => s (τ i) x y) ↔ g τ x y ≠ 0 := by
    rw [← hShift k _ (s l x y)]
    change w k (record s l τ x y) ↔ _
    rw [hp]
    exact ⟨h _ (mem_image.mpr ⟨(τ,x,y),mem_univ _,rfl⟩),fun h' => ⟨p,h'⟩⟩
  have hzero := sum_eq_zero_iff_of_nonneg (s := univ) (f := fun τ : I => g τ x y ^ 2)
    (fun _ _ => sq_nonneg _)
  simp only [ne_eq,hzero,sq_eq_zero_iff,mem_univ,true_implies]
  exact ⟨fun ⟨τ,hτ⟩ hh => (he τ).mp hτ (hh τ),fun hh => by
    by_contra hz
    exact hh fun τ => not_ne_iff.mp fun ht => hz ⟨τ,(he τ).mpr ht⟩⟩

omit [AddCommGroup E] in
theorem Detects.union (h : Detects w s m d) (hk : 3 ≤ k) (hkd : k ≤ d)
    (hl : l ≤ a) (ha : a ≤ r) (hr : r ≤ m) :
    Detected (fun x y => Event w s k l a x y ∨ Event w s k a r x y)
      (2^detectorBits k d) := by
  obtain ⟨f,hf,hf₀,h₁⟩ := h k hk hkd l a hl (ha.trans hr)
  obtain ⟨g,hg,hg₀,h₂⟩ := h k hk hkd a r ha hr
  have hp := detector_pos (k := k) (d := d) (by omega) (by omega)
  refine ⟨_,(hf.add hg).relax ?_,?_⟩
  · rw [← two_mul,← pow_succ',Nat.sub_add_cancel hp]
  intro x y
  simp only [h₁,h₂]
  have hfx := hf₀ x y
  have hgx := hg₀ x y
  change _ ↔ f x y + g x y ≠ 0
  constructor
  · rintro (hh|hh) he
    · exact hh (by linarith)
    · exact hh (by linarith)
  · contrapose!
    rintro ⟨hf,hg⟩
    rw [hf,hg,add_zero]

end LogRank.Ordered
