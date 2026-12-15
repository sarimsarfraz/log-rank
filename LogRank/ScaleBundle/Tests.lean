module

public import LogRank.ScaleBundle.Bounds

/-!
# Feasible blocks and the first family of tests
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

namespace Bundle

variable {H G I J : Type} [Fintype H] [Fintype G] [Fintype J]
  {W : J → Type} [∀ j, Fintype (W j)] {s : ℕ}
  {N : Gauge (∀ j, W j)} {Y : Gauge G} {C : Matrix (∀ j, W j) (H × G) ℝ}
  {β : I → G → ℝ} {w : ∀ j, W j → ℝ} {p : Fin s → H → ℝ} {y : Fin s → G → ℝ}
  {F α Q R L h t b : ℝ}

lemma card_pos_one (hs : 0 < (s:ℝ)) : 1 ≤ (s:ℝ) := by
  exact_mod_cast (Nat.cast_pos.mp hs : 0 < s)

lemma scale_bound (hs : 0 < (s:ℝ)) (ha : 0 < α) (hf : gap ≤ F) (hr : 0 ≤ R) :
    (α*F*interval s)⁻¹*R ≤ (s:ℝ)*R/α := by
  have h₁ : 1 ≤ F := by linarith only [gap_large,hf]
  have h₂ : 0 < F := by linarith only [h₁]
  have h₃ : √(s:ℝ) ≤ s :=
    (sqrt_le_iff.mpr ⟨hs.le,le_self_pow₀ (card_pos_one hs) (by decide)⟩)
  have h₄ := h₃.trans (le_mul_of_one_le_right hs.le h₁)
  rw [interval,mul_inv,inv_inv,← div_eq_inv_mul]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h₄ hr]

def insertMap (C : Matrix (∀ j, W j) (H × G) ℝ) (z : G → ℝ) :
    Matrix (∀ j, W j) H ℝ := C * appendVec z

omit [Fintype J] [∀ j, Fintype (W j)] in
lemma insert_mul (C : Matrix (∀ j, W j) (H × G) ℝ) (x : H → ℝ) (z : G → ℝ) :
    insertMap C z *ᵥ x = C *ᵥ prodVec x z := by
  rw [insertMap,← mulVec_mulVec,appendVec_mul]
  rfl

lemma insert_bound {z : G → ℝ} (hr : 0 ≤ R) (hc : Bound C R) (hz : vnorm z ≤ 1) :
    Bound (insertMap C z) R :=
  hc.post ((append_bound z).mono hz).small hr

def tests (s : ℕ) (C : Matrix (∀ j, W j) (H × G) ℝ) (β : I → G → ℝ) (α F : ℝ)
    (k : Fin s × I) : Matrix (∀ j, W j) (Space s H) ℝ :=
  (α*F*interval s)⁻¹ • (insertMap C (β k.2) * project H k.1)

omit [Fintype J] [∀ j, Fintype (W j)] in
lemma tests_mul (s : ℕ) (C : Matrix (∀ j, W j) (H × G) ℝ) (β : I → G → ℝ)
    (α F : ℝ) (l : Fin s) (i : I) (x : Space s H → ℝ) :
    tests s C β α F (l,i) *ᵥ x =
      (α*F*interval s)⁻¹ • (C *ᵥ prodVec (part x l) (β i)) := by
  rw [tests,smul_mulVec,← mulVec_mulVec,project_mul,insert_mul]

lemma tests_bound (hs : 0 < (s:ℝ)) (ha : 0 < α) (hf : gap ≤ F) (hr : 0 ≤ R)
    (hc : Bound C R) (hy : ∀ i, Y.adm (β i)) : ∀ k, Bound (tests s C β α F k) ((s:ℝ)*R/α) := by
  have hpos := gap_pos.trans_le hf
  have hv := interval_pos hs
  intro k
  refine Bound.mono (((insert_bound hr hc (hy k.2).1).post (project_bound H k.1) hr).scale _) ?_
  rw [abs_of_pos (by positivity)]
  exact scale_bound hs ha hf hr

omit [Fintype H] [Fintype G] in
lemma scale_left (c : ℝ) (x : H → ℝ) (z : G → ℝ) :
    prodVec (c • x) z = c • prodVec x z := by
  simpa only [one_smul,mul_one] using prodVec_scale c 1 x z

lemma pad_tests (hs : 0 < (s:ℝ)) (ha : 0 < α) (hf : gap ≤ F)
    (hp : ∀ l, feasible N C β α (p l)) :
    firstTests N (tests s C β α F) (pad p) (1/F) := by
  have hpos := gap_pos.trans_le hf
  have hv := interval_pos hs
  rintro ⟨l,i⟩
  rw [tests_mul,part_pad,scale_left,mulVec_smul,smul_smul]
  refine (pass_scaled (by positivity) ((hp l).2 i)).mono ?_
  exact le_of_eq (by field_simp)

end Bundle
end LogRank.ScaleTransfer.Coord
