module
public import LogRank.ScaleModel.CSlice

/-! Controlled partial evaluations at complex product directions. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate


variable {U H Z J : Type} [Fintype U] [Fintype H] [Fintype Z] [Fintype J]
  {p i : ℕ} {A : Coeff p U H Z} {P S D t : ℝ} {v : Fin p → U → ℂ}

def partialMap (A : Coeff p U H Z) (s : Finset (Fin p)) (v : Fin p → U → ℂ) :
    Matrix Z (Word U s.card × H) ℂ :=
  cslice (pop (canonical A) (card_sub s)) (cword (v ∘ frozen s))

/-- The paid amplitude is the p-th power of the extra scalar t. -/
structure Directions (A : Coeff p U H Z) (P S t : ℝ) (v : Fin p → U → ℂ) : Prop where
  nn : 0 ≤ t
  le_one : t ≤ 1
  unit : ∀ i, cnorm (v i) ≤ 1
  cap : ∀ s, COp (((t^p:ℝ):ℂ) • partialMap A s v) (P * S^s.card)

def Accepted (A : Coeff p U H Z) (P S : ℝ) (z : Word U p → ℂ) : Prop :=
  ∃ (t : ℝ) (v : Fin p → U → ℂ), Directions A P S t v ∧
    z = ((t^p:ℝ):ℂ) • cword v

lemma partialMap_bound (ha : Op (canonical A) D) (hv : ∀ i, cnorm (v i) ≤ 1)
    (s : Finset (Fin p)) : COp (partialMap A s v) D :=
  ((ha.pop _).cslice _).mono
    (mul_le_of_le_one_right ha.nn (cword_unit fun _ => hv _))

lemma COp.unscale {A : Matrix Z H ℂ} (ht : 0 < t) (h : COp ((t:ℂ) • A) P) :
    COp A (P/t) := by
  refine ⟨div_nonneg h.nn ht.le,fun w => ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ ht, mul_comm]
  have hi := h.apply w
  rwa [smul_mulVec, cnorm_real_smul, abs_of_pos ht] at hi

lemma interpolated {A : Matrix Z H ℂ} {q : ℕ}
    (ha : COp A (P*S^p)) (hb : COp (((t^p:ℝ):ℂ) • A) (P*S^q))
    (ht : 0 ≤ t) (hp : 0 ≤ P) (hs : 1 ≤ S) (hi : i ≤ p) :
    COp (((t^(p-i):ℝ):ℂ) • A) (P*S^(i+q)) := by
  have hs0 := zero_le_one.trans hs
  have ht0 := pow_nonneg ht (p-i)
  rcases le_or_gt (t*S) 1 with h|h
  · apply (ha.scale ht0).mono
    calc
      _ = (t*S)^(p-i) * (P*S^i) := by
        rw [mul_pow, mul_mul_mul_comm, ← pow_add, Nat.sub_add_cancel hi]
        ring
      _ ≤ P*S^i := mul_le_of_le_one_left (by positivity)
        (pow_le_one₀ (mul_nonneg ht hs0) h)
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by omega)) hp
  · have ht' : 0 < t := pos_of_mul_pos_left (zero_lt_one.trans h) hs0
    apply ((COp.unscale (pow_pos ht' p) hb).scale ht0).mono
    rw [← mul_div_assoc, div_le_iff₀ (pow_pos ht' p)]
    calc
      _ ≤ t^(p-i) * (P*S^q) * (t*S)^i :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ h.le)
      _ = _ := by
        rw [mul_pow t S, pow_add S i q, mul_mul_mul_comm, ← pow_add, Nat.sub_add_cancel hi]
        ring

lemma Directions.paid (h : Directions A P S t v) (ha : Op (canonical A) (P*S^p))
    (hp : 0 ≤ P) (hs : 1 ≤ S) (hi : i ≤ p) (s : Finset (Fin p)) :
    COp (((t^(p-i):ℝ):ℂ) • partialMap A s v) (P*S^(i+s.card)) :=
  interpolated (partialMap_bound ha h.unit _) (h.cap s) h.nn hp hs hi

abbrev Packed (U : Type) (p : ℕ) := Option (Σ _ : Fin p, RealSpace U)

def packPoint (t : ℝ) (v : Fin p → U → ℂ) : Packed U p → ℝ
  | none => t/2
  | some j => joinVec (fun _ => (p+1:ℝ)⁻¹) (fun i => encode (v i)) j / 2

lemma packPoint_unit (h : Directions A P S t v) : vnorm (packPoint t v) ≤ 1 := by
  let y := joinVec (fun _ => (p+1:ℝ)⁻¹) (fun i => encode (v i))
  have hy : vnorm y ≤ 1 := joinVec_unit (by simp) (by simp)
    (fun i => by rw [encode_norm]; exact h.unit i)
  have he : packPoint t v ⬝ᵥ packPoint t v = t^2/4 + (y ⬝ᵥ y)/4 := by
    rw [dot_sq, Fintype.sum_option, dot_sq, Finset.sum_div]
    norm_num [packPoint, div_pow, y]
  rw [vnorm_iff zero_le_one, he]
  linarith only [(vnorm_iff zero_le_one).mp hy, pow_le_one₀ h.nn h.le_one (n := 2)]

def readSlot (U : Type) [Fintype U] (j : Fin p) : Matrix U (Packed U p) ℂ :=
  decode U * ((((p+1:ℝ) • pick (fun _ : Fin p => RealSpace U) j) *
    tailCoord (Σ _ : Fin p, RealSpace U)).map Complex.ofReal)

lemma packPoint_scalar (t : ℝ) (v : Fin p → U → ℂ) :
    scalarCoord _ ⬝ᵥ packPoint t v = t := by
  simp [scalarCoord,packPoint,dotProduct,Fintype.sum_option]
  ring

lemma readSlot_packPoint (t : ℝ) (v : Fin p → U → ℂ) (i : Fin p) :
    readSlot U i *ᵥ lift (packPoint t v) = v i := by
  have he : tailCoord _ *ᵥ packPoint t v =
      joinVec (fun _ => (p+1:ℝ)⁻¹) (fun i => encode (v i)) := by
    ext j
    rw [tailCoord, smul_mulVec, Pi.smul_apply, push_tr_apply, packPoint, smul_eq_mul]
    ring
  rw [readSlot, ← mulVec_mulVec, mul_lift, ← mulVec_mulVec, he,
    pick_join_scaled _ _ (by positivity), decode_encode]

lemma readSlot_op (U : Type) [Fintype U] (i : Fin p) :
    COp (readSlot U i) (4*(p+1:ℝ)) := by
  unfold readSlot
  apply ((decode_op _).comp (((pick_op _ i).scale (by positivity)).comp (tailCoord_op _)).lift).mono
  ring_nf
  exact le_rfl

end LogRank.ScaleModel
