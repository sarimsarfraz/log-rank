module
public import LogRank.ScaleSigns.Variance
public import LogRank.ScaleCuts.Union

/-! A common direction detected after regularization of the violating pairs. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleSlice
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleTransfer ScaleCuts ScaleSigns

variable {X I J S : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype S]
  {μ ν : Law X} {u : X → J → ℝ} {v : X → I → ℝ} {F : S → Matrix I J ℝ}
  {a K D B R c b p T : ℝ} {n L : ℕ}

def Bounded (F : S → Matrix I J ℝ) (R : ℝ) :=
  ∀ z : S → ℝ, vnorm z ≤ 1 → Op (combine F z) R

lemma direction (f : S → ℝ) : ∃ z, vnorm z ≤ 1 ∧ f ⬝ᵥ z = vnorm f := by
  obtain ⟨z,hz,he⟩ := unit_direction f
  refine ⟨z,hz,?_⟩
  rcases (vnorm_nn f).eq_or_lt with hf|hf
  · rw [vnorm_eq_zero.mp hf.symm,zero_dotProduct,vnorm_zero]
  apply mul_left_cancel₀ hf.ne'
  rw [← smul_eq_mul,← dotProduct_smul,← he,← sq,vnorm_sq]

lemma mean_large {f : X → S → ℝ}
    (h : ∀ x, 0 < μ x → 8 ≤ vnorm (f x))
    (hv : μ.E (fun x => vnorm (f x - mean μ f)^2) ≤ 1) :
    7 ≤ vnorm (mean μ f) := by
  have hm : 8 ≤ μ.E (fun x => vnorm (f x - mean μ f) + vnorm (mean μ f)) := by
    conv_lhs => rw [← μ.E_const 8]
    refine μ.E_mono fun x hx => (h x hx).trans ?_
    simpa only [sub_add_cancel] using vnorm_add (f x - mean μ f) (mean μ f)
  have hs : μ.E (fun x => vnorm (f x - mean μ f)) ≤ 1 :=
    le_of_sq_le_sq (by rw [one_pow]; exact (E_square μ _).trans hv) zero_le_one
  rw [Law.E_add,Law.E_const] at hm
  linarith only [hm,hs]

lemma tail_bound {f : X → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ x, 0 < μ x → f x ≤ R) :
    μ.E f ≤ M + R * μ.prob (fun x => M < f x) := by
  rw [Law.prob_E,← Law.E_mul_left,← μ.E_const M,← Law.E_add]
  simp only [Law.E_const]
  apply μ.E_mono
  intro x hx
  split
  · rw [mul_one]
    exact (hf x hx).trans (le_add_of_nonneg_left hM)
  next hn => rw [mul_zero,add_zero]; exact le_of_not_gt hn

lemma direction_hit (h : Change μ ν b) (hr : 0 < R) (hf : Bounded F R)
    (hc : R * (exp b * p) ≤ 1)
    (hu : Bdd ν u 1) (hv : Bdd ν v 1)
    (hg : ∀ x, 0 < ν x → 8 ≤ vnorm (block F (u x) (v x)))
    (he : let f := fun x => block F (u x) (v x)
          ν.E (fun x => vnorm (f x - mean ν f)^2) ≤ 1) :
    ∃ z, vnorm z ≤ 1 ∧ p < μ.prob (fun x => 5 < vnorm (combine F z *ᵥ u x)) := by
  let f := fun x => block F (u x) (v x)
  obtain ⟨z,hz,hd⟩ := direction (mean ν f)
  let g := fun x => vnorm (combine F z *ᵥ u x)
  have hb : ∀ x, 0 < ν x → g x ≤ R := fun x hx => by
    simpa only [mul_one] using (hf z hz).eval (hu x hx)
  have hl : 7 ≤ ν.E g := by
    refine (mean_large hg he).trans ?_
    rw [← hd,mean_dot]
    refine ν.E_mono fun x hx => ?_
    rw [show f x = _ from rfl,block_dot]
    exact (le_abs_self _).trans ((dot_bound _ _).trans
      (mul_le_of_le_one_left (vnorm_nn _) (hv x hx)))
  refine ⟨z,hz,?_⟩
  by_contra! hn
  have hh := mul_le_mul_of_nonneg_left ((h.prob (fun x => 5 < g x)).trans
    (mul_le_mul_of_nonneg_left hn (exp_pos _).le)) hr.le
  have ht := tail_bound (by norm_num : (0:ℝ) ≤ 5) hb
  linarith only [ht,hl,hh.trans hc]

end LogRank.ScaleSlice
