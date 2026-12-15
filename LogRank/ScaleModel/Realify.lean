module
public import LogRank.ScaleModel.Observation

/-! Representing an admitted complex product as one bounded real expression. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate


variable {U H Z J X : Type} [Fintype U] [Fintype H] [Fintype Z] [Fintype J] [Fintype X]
  {p i : ℕ} {P S R t : ℝ} {A : Coeff p U H Z} {D : Matrix H J ℂ}
  {v : Fin p → U → ℂ}

def packedTerm (A : Coeff p U H Z) (D : Matrix H J ℂ) (v : Fin p → U → ℂ)
    (t : ℝ) (i : ℕ) (s : Finset (Fin p)) (w : Packed U p → ℝ) : Matrix (RealSpace Z) J ℝ :=
  (p.choose i : ℝ) • ((scalarCoord _ ⬝ᵥ w)^i •
    observe (((t^(p-i):ℝ):ℂ) • partialMap A s v) D (slotValues w ∘ free s))

omit [Fintype Z] in
lemma packed_line (A : Coeff p U H Z) (D : Matrix H J ℂ) (v : Fin p → U → ℂ)
    (t : ℝ) (w : Packed U p → ℝ) (a : ℝ) :
    packedEvaluation A D (packPoint t v + a • w) =
      ∑ is ∈ range (p+1) ×ˢ (univ : Finset (Fin p)).powerset,
        a^(is.1+is.2.card) • packedTerm A D v t is.1 is.2 w := by
  rw [packedEvaluation, dotProduct_add, packPoint_scalar, dotProduct_smul, smul_eq_mul,
    add_comm t, add_pow, observe_line, Finset.sum_smul, Finset.sum_product]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum]
  refine sum_congr rfl fun s _ => ?_
  simp only [packedTerm, observe_scale, smul_smul, mul_pow, pow_add]
  congr 1
  ring

def slotFactor (p : ℕ) := 2*(4*(p+1:ℝ))

def realFactor (p : ℕ) := (p+1:ℝ)*2^p*2^p

lemma slotFactor_ge (p : ℕ) : 2 ≤ slotFactor p := by
  unfold slotFactor
  linarith only [Nat.cast_nonneg (α := ℝ) p]

lemma realFactor_ge (p : ℕ) : 1 ≤ realFactor p := by
  have hp : 1 ≤ (2:ℝ)^p := one_le_pow₀ (by norm_num)
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by simp) hp) hp

lemma packedTerm_bound (h : Directions A P S t v) (ha : Op (canonical A) (P*S^p))
    (hD : COp D R) (hp : 0 ≤ P) (hs : 1 ≤ S) (hi : i ≤ p) (s : Finset (Fin p)) :
    Rep (i+s.card) (packedTerm A D v t i s)
      ((2^p*P*R)*(slotFactor p*S)^(i+s.card)) := by
  have hb := h.paid ha hp hs hi s
  have hw := observe_rep hb hD (fun j => readSlot_op U (free s j))
  have hc := hw.scalePower (scalarCoord_norm _) (rfl : i+s.card=i+s.card)
  have hf := hc.scale (show 0 ≤ (p.choose i : ℝ) by positivity)
  apply hf.mono
  change (p.choose i:ℝ) * (2^i * (P*S^(i+s.card) * (slotFactor p ^ s.card * R))) ≤ _
  have ht := slotFactor_ge p
  have hr := hD.nn
  calc
    _ ≤ 2^p * (slotFactor p^i * (P*S^(i+s.card) * (slotFactor p ^ s.card * R))) :=
      mul_le_mul (choose_bound _ _) (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by norm_num) ht _) (by positivity)) (by positivity) (by positivity)
    _ = _ := by rw [mul_pow, pow_add (slotFactor p)]; ring

lemma packed_caps {B : Coeff (p+p) (Packed U p) J (RealSpace Z)}
    (hB : ∀ w, atPower B w = packedEvaluation A D w)
    (h : Directions A P S t v) (ha : Op (canonical A) (P*S^p))
    (hD : COp D R) (hp : 0 ≤ P) (hs : 1 ≤ S) :
    Caps B (packPoint t v) (realFactor p*P*R) (slotFactor p*S) := by
  intro k hk
  let s := range (p+1) ×ˢ (univ : Finset (Fin p)).powerset
  have he : realFactor p*P*R*(slotFactor p*S)^k =
      s.card * ((2^p*P*R)*(slotFactor p*S)^k) := by
    simp only [s,card_product,card_range,card_powerset,card_univ,Fintype.card_fin,realFactor]
    push_cast
    ring
  have ht := slotFactor_ge p
  have hr := hD.nn
  rw [he]
  apply jet_estimate_count (s := s) (d := fun is => is.1 + is.2.card)
    (F := fun is => packedTerm A D v t is.1 is.2)
    (fun w a => (hB _).trans (packed_line A D v t w a)) hk (by positivity)
  rintro ⟨i,s⟩ hi rfl
  exact packedTerm_bound h ha hD hp hs (Nat.le_of_lt_succ (mem_range.mp (mem_product.mp hi).1)) _

lemma packed_card (U : Type) [Fintype U] (p : ℕ) :
    (Fintype.card (Packed U p):ℝ) = p*(2*Fintype.card U)+1 := by
  simp [Packed, RealSpace, Fintype.card_sigma, two_mul]


theorem Accepted.expressed {μ : Law X} {z : X → Word U p → ℂ} {y : X → J → ℝ}
    (h : ∀ x, 0 < μ x → Accepted A P S (z x)) (ha : Op (canonical A) (P*S^p))
    (hD : COp D R) (hp : 0 ≤ P) (hs : 1 ≤ S) (hy : Bdd μ y 1) :
    Expressed μ (p+p) (fun x => encode (cslice (canonical A) (z x) *ᵥ (D *ᵥ lift (y x))))
      (p*(2*Fintype.card U)+1) (Fintype.card J) (realFactor p*P*R) (slotFactor p*S) := by
  obtain ⟨B,_,hB⟩ := packed_rep ha hD
  unfold Accepted at h
  choose t v ht using h
  let u := fun x => if hx : 0 < μ x then packPoint (t x hx) (v x hx) else 0
  refine ⟨Packed U p,J,inferInstance,inferInstance,B,u,y,(packed_card U p).le,le_rfl,?_,hy,?_⟩
  · intro x hx
    simp only [u,dite_eq_left hx]
    exact packPoint_unit (ht x hx).1
  · intro x hx
    simp only [u,dite_eq_left hx]
    refine ⟨packed_caps hB (ht x hx).1 ha hD hp hs,?_⟩
    rw [hB, packed_value, (ht x hx).2]

#print axioms Accepted.expressed

end LogRank.ScaleModel
