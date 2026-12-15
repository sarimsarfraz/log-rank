module

public import LogRank.GroupFourier.Orthogonal

/-!
# Fourier weight from a Gram matrix

For a family V whose Gram matrix is a convex combination of normalized
characters, each output coefficient is an adjoint applied to the input
vector. The adjoints have orthogonal source blocks. This gives weight
contraction with arbitrary multiplicities, including missing blocks.
-/
@[expose] public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate Matrix Classical
open Finset
namespace LogRank.GroupEntropy.Table

variable {G A : Type} [Group G] [Fintype G] [Fintype A] (P : Table G A)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (V : G → E)

def readout (T : E) (g : G) : ℂ := ⟪V g,T⟫_ℂ

def embed (a : A) (v : P.Space a) : E :=
  ((P.dim a : ℂ)^2 / Fintype.card G) • ∑ g, P.expand a v g • V g

lemma embed_inner (a : A) (v : P.Space a) (T : E) :
    ⟪P.embed V a v,T⟫_ℂ = ⟪v,P.hat a (readout V T)⟫_ℂ := by
  rw [← inner_conj_symm v, inner_hat]
  simp only [embed,inner_smul_left,sum_inner,map_div₀,map_pow,map_natCast,map_sum,
    map_mul,starRingEnd_self_apply,readout,mul_comm (⟪_,_⟫_ℂ)]

def HasGram (p : A → ℝ) : Prop :=
  ∀ g h : G, ⟪V g,V h⟫_ℂ = ∑ a, (p a : ℂ) * P.theta a (g * h⁻¹)

lemma weighted_project (a b : A) (v : P.Space a) (g : G) :
    ((P.dim b : ℂ)^2 / Fintype.card G) *
       (∑ h, P.expand a v h * P.theta b (g * h⁻¹)) =
      if a = b then P.expand a v g else 0 := by
  simp_rw [← feat_inner, ← inner_smul_right, ← inner_sum]
  rw [← inner_smul_right, ← hat_apply]
  by_cases h : a = b
  · subst b
    rw [hat_expand,ite_eq_left rfl,expand_apply]
  rw [hat_expand_ne _ h,ite_eq_right h,inner_zero_right]

variable {P V} {p : A → ℝ}

lemma HasGram.readout_embed (h : P.HasGram V p) (a : A) (v : P.Space a) :
    readout V (P.embed V a v) = (p a : ℂ) • P.expand a v := by
  funext g
  simp only [readout,embed,inner_smul_right,inner_sum,h _ _,mul_sum, Pi.smul_apply,smul_eq_mul]
  rw [sum_comm]
  rw [sum_eq_single a]
  · have he := P.weighted_project a a v g
    rw [ite_eq_left rfl] at he
    rw [← he,mul_sum,mul_sum]
    exact sum_congr rfl fun x _ => by ring
  · intro b _ hb
    have hb' : ((P.dim a : ℂ)^2 / Fintype.card G) *
        (∑ x, P.expand a v x * P.theta b (g * x⁻¹)) = 0 := by
      have he := P.weighted_project a b v g
      rw [ite_eq_right (Ne.symm hb)] at he
      have hn : ((P.dim b : ℂ)^2 / Fintype.card G) ≠ 0 :=
        div_ne_zero (pow_ne_zero _ (P.dim_ne b)) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      rw [(mul_eq_zero.mp he).resolve_left hn,mul_zero]
    calc
      _ = (p b : ℂ) * (((P.dim a : ℂ)^2 / Fintype.card G) *
          ∑ x, P.expand a v x * P.theta b (g * x⁻¹)) := by
        simp only [mul_sum]
        exact sum_congr rfl fun x _ => by ring
      _ = 0 := by rw [hb',mul_zero]
  · simp

lemma complex_norm_sq (x : E) : (‖x‖ : ℂ)^2 = ⟪x,x⟫_ℂ :=
  (inner_self_eq_norm_sq_to_K x).symm

lemma HasGram.embed_self (h : P.HasGram V p) (a : A) (v : P.Space a) :
    ‖P.embed V a v‖ ^ 2 = p a * ‖v‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow]
  rw [complex_norm_sq,complex_norm_sq]
  rw [embed_inner, h.readout_embed, map_smul, hat_expand, inner_smul_right]

lemma HasGram.embed_cross (h : P.HasGram V p) {a b : A} (hab : a ≠ b)
    (v : P.Space a) (w : P.Space b) :
    ⟪P.embed V a v, P.embed V b w⟫_ℂ = 0 := by
  rw [embed_inner, h.readout_embed, map_smul, hat_expand_ne _ (Ne.symm hab),
    smul_zero, inner_zero_right]

lemma HasGram.norm_embed_sum (h : P.HasGram V p) (v : ∀ a, P.Space a) :
    ‖∑ a, P.embed V a (v a)‖ ^ 2 = ∑ a, p a * ‖v a‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,Complex.ofReal_sum]
  rw [complex_norm_sq]
  rw [sum_inner]
  refine sum_congr rfl fun a ha => ?_
  rw [inner_sum,sum_eq_single_of_mem a ha,inner_self_eq_norm_sq_to_K]
  · change (‖P.embed V a (v a)‖ : ℂ)^2 = _
    rw [← Complex.ofReal_pow,h.embed_self]
  · exact fun b _ hb => h.embed_cross (Ne.symm hb) _ _

theorem HasGram.vanish (h : P.HasGram V p) (a : A) (ha : p a = 0) (T : E) :
    P.hat a (readout V T) = 0 := by
  apply ext_inner_left ℂ
  intro v
  have he := h.embed_self a v
  rw [ha, zero_mul] at he
  have hz : P.embed V a v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp he)
  rw [← embed_inner,hz,inner_zero_left,inner_zero_right]


def direction (v : E) : E := (‖v‖ : ℂ)⁻¹ • v

lemma norm_direction {v : E} (hv : v ≠ 0) : ‖direction v‖ = 1 := by
  rw [direction, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

lemma norm_direction_le (v : E) : ‖direction v‖ ≤ 1 := by
  by_cases hv : v = 0
  · simp [hv,direction]
  exact (norm_direction hv).le

lemma inner_direction (v : E) : ⟪direction v,v⟫_ℂ = (‖v‖ : ℂ) := by
  by_cases hv : v = 0
  · simp [hv]
  rw [direction,inner_smul_left,map_inv₀,Complex.conj_ofReal,← complex_norm_sq,sq,
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv))]

lemma direction_restore (v : E) : (‖v‖ : ℂ) • direction v = v := by
  by_cases hv : v = 0
  · simp [hv]
  rw [direction,smul_smul,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)),
    one_smul]

theorem HasGram.contract (h : P.HasGram V p) (hp : IsLaw p) (T : E) :
    P.magnitude (readout V T) ≤ ‖T‖ := by
  let f := readout V T
  let v (a : A) := direction (P.hat a f)
  let Y := ∑ a, P.embed V a (v a)
  have hy : ‖Y‖ ≤ 1 := by
    refine le_of_sq_le_sq ?_ zero_le_one
    rw [one_pow,← hp.2]
    unfold Y
    rw [h.norm_embed_sum]
    exact sum_le_sum fun a _ => mul_le_of_le_one_right (hp.1 a)
      (pow_le_one₀ (norm_nonneg _) (norm_direction_le _) )
  have he : ⟪Y,T⟫_ℂ = (P.magnitude f : ℂ) := by
    rw [sum_inner,magnitude,Complex.ofReal_sum]
    exact sum_congr rfl fun a _ => by rw [embed_inner]; exact inner_direction _
  calc
    _ ≤ ‖(P.magnitude f : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _
    _ ≤ ‖T‖ := by
      rw [← he]
      exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hy)

end LogRank.GroupEntropy.Table
