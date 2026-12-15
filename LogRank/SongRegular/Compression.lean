module

public import LogRank.SongRegular.Descent
public import LogRank.SongRegular.Variation

/-!
# Compression to any linear system of white coordinates
-/

@[expose] public section
noncomputable section
namespace LogRank.SongZhang.Adaptive
open Entropy Entropy.Law PowersEntropy Matrix Finset Real Gram
open scoped Classical Matrix ComplexOrder

variable {X α ι : Type} [Fintype X] [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {a : X → α → ℝ} {p₀ p q : Law X} {R T : Mat α} {ε V : ℝ}

variable {u : X → ι → ℝ} {U : Mat α} {J : Matrix ι α ℝ}

omit [DecidableEq α] [DecidableEq ι] in
lemma transpose_bound (hJ : ∀ z, (Jᵀ *ᵥ z) ⬝ᵥ (Jᵀ *ᵥ z) ≤ (5/4) * (z ⬝ᵥ z)) (x : α → ℝ) :
    (J *ᵥ x) ⬝ᵥ (J *ᵥ x) ≤ (5/4) * (x ⬝ᵥ x) := by
  let y := J *ᵥ x
  have he : y ⬝ᵥ y = (Jᵀ *ᵥ y) ⬝ᵥ x := mv_dot J y x
  have hl := (dot_cs (Jᵀ *ᵥ y) x).trans (mul_le_mul_of_nonneg_right (hJ y) (dot_nn x))
  rw [← he] at hl
  change y ⬝ᵥ y ≤ _
  rcases (dot_nn y).eq_or_lt with h|h
  · rw [← h]; exact mul_nonneg (by norm_num) (dot_nn _)
  apply le_of_mul_le_mul_left _ h
  linarith only [hl]

omit [DecidableEq α] [DecidableEq ι] in
lemma hs2_left_bound {κ : Type} [Fintype κ] (A : Matrix α κ ℝ)
    (hJ : ∀ z, (Jᵀ *ᵥ z) ⬝ᵥ (Jᵀ *ᵥ z) ≤ (5/4) * (z ⬝ᵥ z)) :
    hs2 (J * A) ≤ (5/4) * hs2 A := by
  rw [hs2_cols,hs2_cols,Finset.mul_sum]
  exact sum_le_sum fun i _ => transpose_bound hJ (A.col i)

omit [DecidableEq α] [DecidableEq ι] in
lemma hs2_compress_bound (A : Mat α)
    (hJ : ∀ z, (Jᵀ *ᵥ z) ⬝ᵥ (Jᵀ *ᵥ z) ≤ (5/4) * (z ⬝ᵥ z)) :
    hs2 (J * A * Jᵀ) ≤ (5/4)^2 * hs2 A := by
  rw [← hs2_transpose,transpose_mul,transpose_transpose,sq,mul_assoc]
  refine (hs2_left_bound _ hJ).trans ?_
  rw [hs2_transpose]
  exact mul_le_mul_of_nonneg_left (hs2_left_bound _ hJ) (by norm_num)

omit [DecidableEq α] [Fintype α] in
lemma second_congr {b : X → α → ℝ} (he : ∀ x, 0 < p x → a x = b x) :
    second p a = second p b := by
  refine sum_congr rfl fun x _ => ?_
  rcases (p.nn x).eq_or_lt with hx | hx
  · rw [← hx,zero_smul,zero_smul]
  rw [he _ hx]

omit [DecidableEq α] [Fintype α] in
lemma mixed_congr {b : X → α → ℝ} (he : ∀ x, 0 < p x → a x = b x) (f : X → ℝ) :
    mixed p a f = mixed p b f := by
  refine sum_congr rfl fun x _ => ?_
  rcases (p.nn x).eq_or_lt with hx | hx
  · rw [← hx,zero_mul,zero_smul,zero_smul]
  rw [he _ hx]

lemma Stable.compression (h : Stable a p₀ p ε V R T) (hε : 0 < ε) (hu : Fits a p ε R U)
    (hspan : ∀ i, ∃ w : α → ℝ, ∀ x, 0 < p x → u x i = a x ⬝ᵥ w) (hw : White p u) :
    ∃ J : Matrix ι α ℝ, (∀ x, 0 < p x → J *ᵥ (T *ᵥ a x) = u x) ∧
      ∀ z, (Jᵀ *ᵥ z) ⬝ᵥ (Jᵀ *ᵥ z) ≤ (5/4) * (z ⬝ᵥ z) := by
  choose w he using hspan
  let L : Matrix ι α ℝ := Matrix.of w
  let W := L * U
  have hW (x) (hx : 0 < p x) : W *ᵥ a x = u x := by
    rw [show W = L * U from rfl,← mulVec_mulVec,hu.fix_rows x hx]
    funext i
    rw [he i x hx,dotProduct_comm]
    rfl
  have hw' : W * second p a * Wᵀ = 1 := by
    rw [map_second,second_congr hW]
    exact hw
  let B := cov a p ε R
  let J := W * B * Tᵀ
  have hJT : J * T = W := by
    rw [show J = W * B * Tᵀ from rfl,Matrix.mul_assoc,Matrix.mul_assoc,
      ← Matrix.mul_assoc B,white_left h.white,Matrix.mul_one]
  refine ⟨J,fun x hx => by rw [mulVec_mulVec,hJT,hW x hx],fun z => ?_⟩
  have hs : Bᵀ = B := symm_of_psd (cov_pd a p h.pd hε).posSemidef
  have hJT' : Jᵀ = T * B * Wᵀ := by
    rw [show J = W * B * Tᵀ from rfl,transpose_mul,transpose_mul,transpose_transpose,hs,
      Matrix.mul_assoc]
  have hJJ : J * Jᵀ = W * B * Wᵀ := by
    rw [hJT',← Matrix.mul_assoc,← Matrix.mul_assoc,hJT]
  have hA : quad (second p a) (Wᵀ *ᵥ z) = z ⬝ᵥ z := by
    rw [← quad_compress,transpose_transpose,hw',quad_one]
  have hR : 4 * ε * quad R (Wᵀ *ᵥ z) ≤ z ⬝ᵥ z := by
    rw [← hA,show W = L * U from rfl,transpose_mul,← mulVec_mulVec]
    exact hu.lower _
  rw [← quad_gram,transpose_transpose,hJJ]
  have he' : quad (W * B * Wᵀ) z = quad B (Wᵀ *ᵥ z) := by
    simpa only [transpose_transpose] using quad_compress Wᵀ B z
  rw [he',show B = cov a p ε R from rfl,cov,quad_plus,quad_smul,hA]
  linarith only [hR]

lemma Stable.mixed_bound (h : Stable a p₀ p ε V R T) (hε : 0 < ε) (hV : 0 < V)
    (hu : Fits a p ε R U) (hspan : ∀ i, ∃ w : α → ℝ, ∀ x, 0 < p x → u x i = a x ⬝ᵥ w)
    (hw : White p u) {f : X → ℝ} (hf : p.E f = 0) :
    hs2 (mixed p u f) ≤ 4 * V * p.E (fun x => (f x)^2) := by
  obtain ⟨J,he,hJ⟩ := h.compression hε hu hspan hw
  have hle := hs2_compress_bound (T * mixed p a f * Tᵀ) hJ
  rw [map_mixed,map_mixed,mixed_congr he] at hle
  have hv := h.variation hε hV hf
  rw [map_mixed] at hv
  linarith only [hle,hv,mul_nonneg hV.le (p.E_nonneg fun x => sq_nonneg (f x))]

omit [DecidableEq ι] in
lemma mixed_trace (p : Law X) (u : X → ι → ℝ) (f : X → ℝ) (F : Mat ι) :
    (F * mixed p u f).trace = p.E fun x => f x * quad F (u x) := by
  simp only [mixed,Matrix.mul_sum,Matrix.mul_smul,trace_sum,trace_smul,smul_eq_mul,quad_trace,
    Law.E,mul_assoc]

lemma Stable.quadratic (h : Stable a p₀ p ε V R T) (hε : 0 < ε) (hV : 0 < V)
    (hu : Fits a p ε R U) (hspan : ∀ i, ∃ w : α → ℝ, ∀ x, 0 < p x → u x i = a x ⬝ᵥ w)
    (hw : White p u) : Quadratic p u (4 * V) := by
  intro F
  let f := fun x => quad F (u x) - F.trace
  let s := p.E fun x => (f x)^2
  have hs : 0 ≤ s := p.E_nonneg fun _ => sq_nonneg _
  have hf : p.E f = 0 := by
    have hq : p.E (fun x => quad F (u x)) = (F * second p u).trace := by
      simp only [Law.E,quad_trace,second,Matrix.mul_sum,Matrix.mul_smul,trace_sum,
        trace_smul,smul_eq_mul]
    rw [show f = fun x => quad F (u x) - F.trace from rfl,E_sub,hq,E_const,hw,
      Matrix.mul_one,sub_self]
  have hm : (F * mixed p u f).trace = s := by
    rw [mixed_trace]
    have ht : p.E (fun x => f x * quad F (u x)) = s + F.trace * p.E f := by
      unfold s
      rw [← E_mul_left,← E_add]
      exact p.E_congr fun _ _ => by unfold f; ring
    rw [ht,hf,mul_zero,add_zero]
  have hl := hs2_cs Fᵀ (mixed p u f)
  rw [transpose_transpose,hm,hs2_transpose] at hl
  have hle := hl.trans (mul_le_mul_of_nonneg_left (h.mixed_bound hε hV hu hspan hw hf) (hs2_nn _))
  change s^2 ≤ hs2 F * (4 * V * s) at hle
  change s ≤ 4 * V * hs2 F
  rcases hs.eq_or_lt with hz|hp
  · rw [← hz]; exact mul_nonneg (by positivity) (hs2_nn _)
  apply le_of_mul_le_mul_left _ hp
  linarith only [hle]

end LogRank.SongZhang.Adaptive
