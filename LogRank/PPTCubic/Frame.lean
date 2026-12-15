module
public import LogRank.PPTCubic.Fourth
public import LogRank.PPTCubic.Cover

/-!
# The sign frame supplies positive covariance and directional control
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Cubic
open Packing Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {I X Y : Type} [Fintype I] [Fintype Y]
  {u : X → I → ℝ} {v : Y → I → ℝ} {μ : Law Y} {f : X → Y → Bool} {κ : ℝ}

def delta (p : I × I) : ℝ := if p.1 = p.2 then 1 else 0

def feature (μ : Law Y) (v : Y → I → ℝ) : Matrix Y (I × I) ℂ :=
  Matrix.of fun y p => ↑(√(μ y) * (v y p.1 * v y p.2 - delta p))

omit [Fintype I] in
lemma covariance (hi : Isotropic μ v) (p q : I × I) :
    μ.E (fun y => (v y p.1 * v y p.2 - delta p) * (v y q.1 * v y q.2 - delta q)) =
    μ.E (fun y => v y p.1 * v y p.2 * (v y q.1 * v y q.2)) - delta p * delta q := by
  have he (a b c d : ℝ) : (a-b)*(c-d) = a*c - d*a - b*c + b*d := by ring
  simp only [he,Law.E_add,Law.E_sub,Law.E_const,Law.E_mul_left,
    hi p.1 p.2,hi q.1 q.2]
  unfold delta
  ring

omit [Fintype I] in
lemma feature_gram (hi : Isotropic μ v) : (feature μ v)ᴴ * feature μ v = centered (fourth μ v) := by
  ext p q
  have he (p : I × I) : kr p.1 p.2 = ↑(delta p) := by
    unfold kr delta
    split <;> simp
  simp only [Matrix.mul_apply,centered,fourth,feature,Matrix.of_apply,conjTranspose_apply,
    Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,← Complex.ofReal_sum,he,
    ← Complex.ofReal_sub,Complex.ofReal_inj,← covariance hi]
  unfold Law.E
  refine sum_congr rfl fun y _ => ?_
  rw [mul_mul_mul_comm,mul_self_sqrt (μ.nn y)]

theorem frame_witness (hf : Represents f u v) (hi : Isotropic μ v) (hk : 1 ≤ κ)
    (hb : Op (centered (fourth μ v)) κ) :
    Witness u (correction (centered (fourth μ v)) 1) (2*√κ) :=
  of_fourth (fourth_herm μ v) (fourth_pt μ v) (fourth_middle μ v)
    (hf.unit hi) (hf.fix hi) (feature_gram hi) hk hb

variable [Fintype X]

def rowCost (r : ℕ) (κ : ℝ) := log 2 + 2^35 * κ * log ((r:ℝ)+1)^2

lemma rowCost_nn (r : ℕ) (hk : 1 ≤ κ) : 0 ≤ rowCost r κ := by
  have ht := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  unfold rowCost
  positivity

lemma frame_split (hf : Represents f u v) (hi : Isotropic μ v) (hk : 1 ≤ κ)
    (hb : Op (centered (fourth μ v)) κ) (y : Y) (b : Bool) :
    (((univ.image f).filter fun r => r y = b).card : ℝ) ≤ exp (2 * tax I (2*√κ)) := by
  let S := (univ.image f).filter fun r => r y = b
  have he (r : ↥S) : ∃ x, f x = r.val := by
    obtain ⟨x,_,hx⟩ := mem_image.mp (mem_filter.mp r.property).1
    exact ⟨x,hx⟩
  choose a ha using he
  have hg (r : ↥S) : f (a r) y = b := by
    rw [ha]
    exact (mem_filter.mp r.property).2
  have hp : 0 < κ := zero_lt_one.trans_le hk
  have h := packing ((frame_witness hf hi hk hb).precomp a) (by positivity) fun x z hxz =>
    (by positivity : 0 < 1/κ^2).trans_le
      (hf.separates hi hk hb ⟨y,(hg x).trans (hg z).symm⟩
        (fun h' => hxz (Subtype.ext ((ha x).symm.trans (h'.trans (ha z))))))
  rw [Fintype.card_coe] at h
  exact exp_of_log_card h

/-- The excess over one orientation bit is linear in the centered fourth moment. -/
theorem frame_rows (hf : Represents f u v) (hi : Isotropic μ v) (hk : 1 ≤ κ)
    (hb : Op (centered (fourth μ v)) κ) :
    log (univ.image f).card ≤ rowCost (Fintype.card I) κ := by
  obtain ⟨y,_⟩ := μ.exists_pos
  have ht := frame_split hf hi hk hb y true
  have hh := frame_split hf hi hk hb y false
  have hc := card_filter_add_card_filter_not (s:=univ.image f) (fun r => r y = true)
  simp only [Bool.not_eq_true] at hc
  have he : ((univ.image f).card:ℝ) ≤ exp (log 2 + 2 * tax I (2*√κ)) := by
    rw [exp_add,exp_log (by norm_num : (0:ℝ) < 2),two_mul,← hc,Nat.cast_add]
    exact add_le_add ht hh
  by_cases hz : (univ.image f).card = 0
  · rw [hz,Nat.cast_zero,log_zero]; exact rowCost_nn _ hk
  have h := log_le_log (by positivity) he
  rw [log_exp] at h
  refine h.trans_eq ?_
  rw [rowCost,tax,Fintype.card_option,Nat.cast_add,Nat.cast_one,
    mul_pow (2:ℝ) (√κ),sq_sqrt (zero_le_one.trans hk)]
  ring

end LogRank.PPT.Cubic
