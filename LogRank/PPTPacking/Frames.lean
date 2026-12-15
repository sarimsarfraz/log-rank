module
public import LogRank.PPTPacking.Kurtosis
public import LogRank.PPTPacking.Protocol

/-!
# An explicit deterministic communication criterion from the fourth moment
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Packing
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {I X Y : Type} [Fintype I] [Fintype Y] {κ : ℝ}
  {μ : Law Y} {u : X → I → ℝ} {v : Y → I → ℝ} {f : X → Y → Bool}

lemma Represents.separates (h : Represents f u v) (hi : Isotropic μ v) (hk : 1 ≤ κ)
    (hb : Op (centered (fourth μ v)) κ)
    {x z : X} (h₀ : ∃ y, f x y = f z y) (h₁ : f x ≠ f z) :
    1/κ^2 ≤ gap (u x) (u z) := by
  have hp : 0 < κ := zero_lt_one.trans_le hk
  have hx := h.unit hi x
  have hz := h.unit hi z
  have he (y) : ∑ i, (u x i - u z i) * v y i =
      LogRank.sign (f x y) - LogRank.sign (f z y) := by
    simp only [sub_mul,sum_sub_distrib,h x,h z]
  have he' (y) : ∑ i, (u x i + u z i) * v y i =
      LogRank.sign (f x y) + LogRank.sign (f z y) := by
    simp only [add_mul,sum_add_distrib,h x,h z]
  have hD := energy_floor hi hb hp.le (fun i => u x i - u z i)
    (fun y => by rw [he]; cases f x y <;> cases f z y <;> norm_num [LogRank.sign])
    (by
      obtain ⟨y,hy⟩ := Function.ne_iff.mp h₁
      exact ⟨y,by rw [he]; exact sub_ne_zero.mpr (sign_injective.ne hy)⟩)
  have hS := energy_floor hi hb hp.le (fun i => u x i + u z i)
    (fun y => by rw [he']; cases f x y <;> cases f z y <;> norm_num [LogRank.sign])
    (by
      obtain ⟨y,hy⟩ := h₀
      exact ⟨y,by rw [he',hy]; cases f z y <;> norm_num [LogRank.sign]⟩)
  have hl : 2/κ ≤ 4/(κ+1) := by
    rw [div_le_div_iff₀ hp (by positivity)]
    linarith only [hk]
  have hh := mul_le_mul (hl.trans hD) (hl.trans hS) (by positivity) (by positivity)
  unfold UnitVec at hx hz
  simp only [sub_sq,add_sq,sum_add_distrib,sum_sub_distrib,mul_assoc,← Finset.mul_sum,
    hx,hz] at hh
  rw [← sq,div_pow] at hh
  unfold gap
  rw [div_eq_mul_inv] at hh ⊢
  linarith only [hh]

variable [Fintype X]

lemma Represents.split (h : Represents f u v) (hi : Isotropic μ v) (hk : 1 ≤ κ)
    (hb : Op (centered (fourth μ v)) κ) (y : Y) (b : Bool) :
    (((univ.image f).filter fun r => r y = b).card : ℝ) ≤
      exp (bound (Fintype.card I) κ (1/(2*κ))) := by
  let S := (univ.image f).filter fun r => r y = b
  have he (r : ↥S) : ∃ x, f x = r.val := by
    obtain ⟨x,_,hx⟩ := mem_image.mp (mem_filter.mp r.property).1
    exact ⟨x,hx⟩
  choose a ha using he
  have hf (r : ↥S) : f (a r) y = b := by
    rw [ha]
    exact (mem_filter.mp r.property).2
  have hp : 0 < κ := zero_lt_one.trans_le hk
  have hs := ((h.interpolates hi hk hb).secants (h.unit hi)).local.precomp a
  have hg := packing (by positivity : 0 < 1/(2*κ)) (fun r => h.unit hi (a r)) hs hk
    fun x z hxz => h.separates hi hk hb ⟨y,(hf x).trans (hf z).symm⟩
      (fun h' => hxz (Subtype.ext ((ha x).symm.trans (h'.trans (ha z)))))
  rw [Fintype.card_coe] at hg
  exact exp_of_log_card hg

/-- A count without any leverage bound or lower bound on positive column masses. -/
theorem Represents.rows (h : Represents f u v) (hi : Isotropic μ v)
    (hk : 1 ≤ κ) (hb : Op (centered (fourth μ v)) κ) :
    log (univ.image f).card ≤ log 2 + bound (Fintype.card I) κ (1/(2*κ)) := by
  obtain ⟨y,_⟩ := μ.exists_pos
  have ht := h.split hi hk hb y true
  have hf := h.split hi hk hb y false
  have hc := card_filter_add_card_filter_not (s:=univ.image f) (fun r => r y = true)
  simp only [Bool.not_eq_true] at hc
  have h' : ((univ.image f).card:ℝ) ≤ exp (log 2 + bound (Fintype.card I) κ (1/(2*κ))) := by
    rw [exp_add,exp_log (by norm_num : (0:ℝ) < 2),two_mul,← hc,Nat.cast_add]
    exact add_le_add ht hf
  by_cases he : (univ.image f).card = 0
  · rw [he,Nat.cast_zero,log_zero]
    exact add_nonneg (log_nonneg (by norm_num)) (bound_nonneg _ hk _)
  simpa only [log_exp] using log_le_log (by positivity) h'

theorem Represents.protocol (h : Represents f u v) (hi : Isotropic μ v)
    (hk : 1 ≤ κ) (hb : Op (centered (fourth μ v)) κ) (hr : κ ≤ Fintype.card I) :
    let B := bitCost (Fintype.card I) (1/(2*κ))
    (∃ k : ℕ, Sim.Sends f k ∧ Protocol f (k+1) ∧ ((k+1:ℕ):ℝ) ≤ B) ∧
      JointRectangle f B := by
  apply protocol_of_rows (γ:=1/(2*κ)) (r:=Fintype.card I)
  have ht := hk.trans hr
  refine (h.rows hi hk hb).trans (le_trans ?_
    (rowCost_bound (Nat.one_le_cast.mp ht) (1/(2*κ))))
  have hp : 0 < κ := zero_lt_one.trans_le hk
  have h₂ := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have hlog := log_le_log (by positivity : 0 < 2*κ)
    (mul_le_mul_of_nonneg_left hr (by norm_num))
  unfold bound
  gcongr

end LogRank.PPT.Packing
