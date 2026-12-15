module
public import LogRank.ScaleModel.Truncate

/-! High-order pencils have small operator norm on a single common support. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker


open ScaleTransfer ScaleCuts Stretched
open scoped ComplexOrder

variable {X U H Z : Type} [Fintype X] [Fintype U] [Fintype H] [Fintype Z]
  {μ : Law X} {u : X → U → ℝ} {a b P S ε δ : ℝ}
  {p q i j m : ℕ} {A : Coeff p U H Z}

def centered (μ : Law X) (u : X → U → ℝ) (x : X) : U → ℝ :=
  (1/4:ℝ) • (u x - mean μ u)

lemma centered_unit (hu : Bdd μ u 1) : Bdd μ (centered μ u) 1 := by
  intro x hx
  rw [centered, vnorm_scale, abs_of_pos (by norm_num : (0:ℝ)<1/4)]
  linarith only [vnorm_sub (u x) (mean μ u), hu.mean, hu x hx]

lemma centered_spread (h : Spread μ (fun x => u x - mean μ u) a) (ha : 0 ≤ a) :
    Spread μ (centered μ u) a := by
  exact (h.smul (1/4)).mono (by linarith only [ha])

/-- Spectrally small high powers of a centered input, modulo a bounded trace error. -/
def PowerDom (μ : Law X) (u : X → U → ℝ) (m p : ℕ) (a b : ℝ) : Prop :=
  ∀ i, m ≤ i → i ≤ p → ∃ Δ : Mat (Word U i), Δ.PosSemidef ∧ Δ.trace ≤ b ∧
    Dom (second μ (fun x => power i (centered μ u x))) (a • (1 : Mat (Word U i)) + Δ)

lemma power_dom_of_multi {C D K r : ℝ} {L : ℕ} (hm : Multi C L)
    (hK : 2 ≤ K) (hD : 1 ≤ D) (hr : 0 < r) (hr' : r ≤ 1) (he : 0 < ε) (he' : ε ≤ 1)
    (hlarge : (2+D+p+1/r+log (2/ε))^L ≤ log K)
    (hU : ∀ i, i ≤ p → (Fintype.card (Word U i) : ℝ) ≤ K^D)
    (hu : Bdd μ u 1) (hs : Scalar μ K r (centered μ u)) (ha : 0 ≤ a)
    (h : Spread μ (fun x => u x - mean μ u) a)
    (hb : (multiplier C D r)^2 * a ≤ b) (hb' : b ≤ 1) :
    PowerDom μ u m p (2*b^m) (2*ε^2) := by
  have hb0 := (mul_nonneg (sq_nonneg _) ha).trans hb
  intro i hmi hip
  have hs' : (2+D+Fintype.card (Fin i)+1/r+log (2/ε))^L ≤ log K := by
    rw [Fintype.card_fin]
    apply le_trans _ hlarge
    gcongr
    exact add_nonneg (by positivity) (Real.log_nonneg
      ((one_le_div he).mpr (by linarith only [he'])))
  obtain ⟨Δ, hd, ht, hg⟩ := product_spread (μ := μ)
    (U := fun _ : Fin i => U) (u := fun x _ => centered μ u x) (a := fun _ => a)
    hm hK hD hr hr' he he' hs' (hU i hip)
    (fun x hx _ => centered_unit hu x hx) (fun _ => hs) (fun _ => ha)
    (fun _ => centered_spread h ha)
  refine ⟨Δ,hd,ht,hg.trans ?_⟩
  simp only [prod_const, card_univ, Fintype.card_fin, pow_mul, mul_assoc, ← mul_pow]
  apply Dom.plus _ (Dom.refl Δ)
  intro v
  rw [quad_smul,quad_smul,quad_one]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) ha) hb _).trans
      (pow_le_pow_of_le_one hb0 hb' hmi)) (by norm_num)) (dot_nn _)

omit [Fintype Z] in
lemma scaled_slice (B : Coeff i U H Z) (hj : j ≤ i) (x : X) :
    jet B (u x - mean μ u) j =
      slice (((i.choose j : ℝ)*4^(i-j)) • pop (canonical B) (Nat.sub_add_cancel hj))
        (power (i-j) (centered μ u x)) := by
  have he : u x - mean μ u = (4:ℝ) • centered μ u x := by
    rw [centered, smul_smul, show (4:ℝ)*(1/4)=1 by norm_num, one_smul]
  rw [jet_eq _ _ hj, he, atPower_smul, smul_smul, atPower, slice, slice, Matrix.smul_mul]

lemma scaled_slice_cost (hb : Caps A (mean μ u) (2*P) S) (hs : 1 ≤ S)
    (hi : i ≤ p) (hj : j ≤ i) :
    Op (((i.choose j : ℝ)*4^(i-j)) • pop (canonical (jet A (mean μ u) i)) (Nat.sub_add_cancel hj))
      (8^p * (2*P*S^p)) := by
  apply (((hb i hi).canonical.pop _).scale (by positivity)).mono
  have h1 := (choose_bound i j).trans (pow_le_pow_right₀ (by norm_num) hi)
  have h2 := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) ((Nat.sub_le i j).trans hi)
  have h3 : (i.choose j : ℝ)*4^(i-j) ≤ 8^p := by
    simpa only [← mul_pow,show (2:ℝ)*4=8 by norm_num] using mul_le_mul h1 h2
      (by positivity) (by positivity)
  exact mul_le_mul h3 (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs hi) hb.nn)
    (hb i hi).nn (by positivity)


lemma omitted_prob (hb : Caps A (mean μ u) (2*P) S) (hs : 1 ≤ S)
    (h : PowerDom μ u m p a b) (ha : 0 ≤ a)
    (hi : i ≤ p) (hj : j+m ≤ i) (he : 0 < ε) :
    μ.prob (fun x => ¬Op (jet (jet A (mean μ u) i) (u x-mean μ u) j) ε) ≤
      (4 * (a*Fintype.card Z + b) * (8^p * (2*P*S^p))^2) / ε^2 := by
  obtain ⟨Δ, hd, ht, hg⟩ := h (i-j) (by omega) (by omega)
  have hji : j ≤ i := by omega
  have eq : (fun a b : Word U (i-j) => Classical.propDecidable (a=b)) =
      (fun a b : Word U (i-j) => Fintype.decidablePiFintype a b) := Subsingleton.elim _ _
  rw [← eq] at hg
  obtain ⟨f,hf,hE⟩ := slice_error (μ := μ) (u := fun x => power (i-j) (centered μ u x))
    hd ha hg (scaled_slice_cost hb hs hi hji)
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine (prob_markov μ (fun x => sq_nonneg (f x)) _ ?_).trans (hE.trans ?_)
  · intro x _ hx
    rw [scaled_slice _ hji] at hx
    exact pow_le_pow_left₀ he.le (le_of_not_ge (fun hle => hx ((hf x).mono hle))) _
  · gcongr

lemma retain_half {P : X → Prop} (h : μ.prob (fun x => ¬P x) ≤ 1/2) :
    ∃ ν, Shift μ ν (log 2) ∧ ∀ x, 0 < ν x → P x := by
  rw [prob_not] at h
  exact Shift.on_weight (by norm_num : (0:ℝ)<2) (by linarith only [h])

lemma tail_support (hb : Caps A (mean μ u) (2*P) S) (hs : 1 ≤ S)
    (h : PowerDom μ u m p a b) (ha : 0 ≤ a) (hb' : 0 ≤ b)
    (he : 0 < ε)
    (hsmall : (p+1:ℝ)^2 * ((4*(a*Fintype.card Z + b)*(8^p*(2*P*S^p))^2)/ε^2) ≤ 1/2) :
    ∃ ν, Shift μ ν (log 2) ∧ ∀ x, 0 < ν x → TailSmall A q m (mean μ u) (u x) ε := by
  let s := (range (p+1) ×ˢ range (p+1)).filter fun ij => q < ij.1 ∧ ij.2+m ≤ q
  let test : ℕ × ℕ → X → Prop := fun ij x =>
    ¬ Op (jet (jet A (mean μ u) ij.1) (u x-mean μ u) ij.2) ε
  have hh (ij : ℕ × ℕ) (hij : ij ∈ s) :
      μ.prob (test ij) ≤ (4*(a*Fintype.card Z + b)*(8^p*(2*P*S^p))^2)/ε^2 := by
    simp only [s, mem_filter, mem_product, mem_range] at hij
    exact omitted_prob hb hs h ha (by omega) (by omega) he
  apply retain_half
  refine le_trans (prob_mono_on μ (Q := fun x => ∃ ij ∈ s, test ij x) ?_)
    ((prob_union_le μ s test hh).trans (le_trans ?_ hsmall))
  · intro x _ hx
    unfold TailSmall at hx
    push Not at hx
    obtain ⟨i,hi,hip,j,hj,ho⟩ := hx
    refine ⟨(i,j),?_,ho⟩
    simp only [s, mem_filter, mem_product, mem_range]
    omega
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    have ht := Nat.cast_le (α := ℝ) |>.mpr
      (card_filter_le (range (p+1) ×ˢ range (p+1))
        (fun ij => q < ij.1 ∧ ij.2+m ≤ q))
    simpa only [s, card_product, card_range, Nat.cast_mul, Nat.cast_add, Nat.cast_one, sq] using ht

/-- A one-term approximation of lower arity preserving all required partial bounds.
The width of the last slot does not appear in the error condition. -/
theorem compress_dom (hu : Bdd μ u 1)
    (hA : ∀ x, 0 < μ x → Caps A (u x) P S)
    (hmean : Spread μ (fun x => u x - mean μ u) (δ^2)) (hd : 0 ≤ δ)
    (h : PowerDom μ u m p a b) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hq : q ≤ p) (hm : m ≤ q) (hp : 1 ≤ P) (hs : 1 ≤ S) (hD : S ≤ D)
    (hD' : ∀ j, q < j+m → S^q ≤ D^j)
    (he : 0 < ε) (he' : (p+1:ℝ)*ε ≤ 1) (h1 : 2^p * (P*S^p*(p*δ)) ≤ 1)
    (h2 : (p+1:ℝ)^2 * ((4*(a*Fintype.card Z + b)*(8^p*(2*P*S^p))^2)/ε^2) ≤ 1/2) :
    ∃ (ν : Law X) (B : Coeff q (Option U) H Z), Shift μ ν (log 2) ∧
      ∀ x, 0 < ν x → Caps B (padVec (u x)) (truncationFactor q*P) (4*D) ∧
        Op (atPower A (u x) - atPower B (padVec (u x))) ((p+1:ℝ)*ε) := by
  have hc := caps_mean hu hmean hd hp hs h1 hA
  obtain ⟨ν,hν,ht⟩ := tail_support (q := q) hc hs h ha hb he h2
  obtain ⟨B,hB⟩ := truncate A _ hc hu.mean hq hm hp hs hD he.le he' hD'
  exact ⟨ν,B,hν,fun x hx => hB _ (hu x (hν.support hx)) (hA x (hν.support hx)) (ht x hx)⟩

end LogRank.ScaleModel
