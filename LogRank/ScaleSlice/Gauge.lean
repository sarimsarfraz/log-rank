module
public import LogRank.ScaleSlice.Cover

/-! A gauge for all weighted contractions, with uniform control of its excluded mass. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleSlice
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleTransfer ScaleCuts ScaleSigns

variable {X I J S : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype S]
  {μ ν : Law X} {u : X → J → ℝ} {v : X → I → ℝ} {F : S → Matrix I J ℝ}
  {a K D B R c b p T : ℝ} {n L : ℕ}

/-- A bad-gauge event has small probability before any restriction of the law. -/
def Cheap (μ : Law X) (u : X → J → ℝ) (K a b R : ℝ) (N : Gauge J) : Prop :=
  (Fintype.card N.J : ℝ) ≤ exp (K^(9*a)) ∧ (∀ i, Bound (N.B i) R) ∧
    μ.prob (fun x => ¬ N.adm (u x)) ≤ exp (-(K^(b/2)))

def tests (F : S → Matrix I J ℝ) (P : Finset (S → ℝ)) : Gauge J where
  J := P
  E := fun _ => I
  B := fun z => (1/4:ℝ) • combine F z.val

lemma tests_iff (P : Finset (S → ℝ)) (y : J → ℝ) :
    (tests F P).adm y ↔ vnorm y ≤ 1 ∧ ∀ z ∈ P, vnorm (combine F z *ᵥ y) ≤ 4 := by
  rw [Gauge.adm]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro hh z hz
    have h := hh ⟨z,hz⟩
    change vnorm (((1/4:ℝ) • combine F z) *ᵥ y) ≤ 1 at h
    rw [smul_mulVec,vnorm_scale,abs_of_pos (by norm_num : (0:ℝ) < 1/4)] at h
    linarith only [h]
  · intro hh z
    change vnorm (((1/4:ℝ) • combine F z.val) *ᵥ y) ≤ 1
    rw [smul_mulVec,vnorm_scale,abs_of_pos (by norm_num : (0:ℝ) < 1/4)]
    linarith only [hh z.val z.property]

lemma single_test {A : Matrix I J ℝ} (ha : Op A R) (hr : 0 < R)
    (hu : Scalar μ K b u) (he : μ.E (fun x => vnorm (A *ᵥ u x)^2) ≤ 1) :
    μ.prob (fun x => 4 < vnorm (A *ᵥ u x)) ≤ 2 * exp (-(K^b) * (1/R^2)^2) := by
  let P := (1/R^2) • (Aᵀ*A)
  have hp : Small P := by
    have h := (ha.transpose.comp ha).scale (by positivity : 0 ≤ 1/R^2)
    rw [← sq,one_div,inv_mul_cancel₀ (by positivity)] at h
    simpa only [P,one_div] using h.small
  have heq (x) : quad P (u x) = 1/R^2 * vnorm (A *ᵥ u x)^2 := by
    rw [show P = _ from rfl,quad_smul,quad_gram,vnorm_sq]
  have hh := hu P hp (1/R^2) (by positivity)
  simp only [heq,Law.E_mul_left] at hh
  refine le_trans (μ.prob_mono fun x hx => ?_) hh
  apply lt_of_lt_of_le _ (le_abs_self _)
  rw [← mul_sub]
  exact lt_mul_of_one_lt_right (by positivity) (by nlinarith)

theorem Setting.gauge (h : Setting F K a B D R T L) (g : Regularization L)
    (hb : 36*a ≤ b) (hu : Bdd μ u 1) (hs : Scalar μ K b u)
    (he : ∀ z, vnorm z ≤ 1 → μ.E (fun x => vnorm (combine F z *ᵥ u x)^2) ≤ 1) :
    ∃ N : Gauge J, Cheap μ u K a b R N ∧
      ∀ y, N.adm y → ∀ t, vnorm t ≤ 1 → vnorm (block F y t) ≤ 8 := by
  obtain ⟨P,hc,hz,hh⟩ := h.cover g
  have hr : 0 < R := by linarith [h.size]
  have ha := h.room.pos
  have hm : Room K b B := ⟨h.room.two,by linarith,h.room.four,
    (one_div_le_one_div_of_le ha (by linarith)).trans h.room.inv,h.room.ample⟩
  refine ⟨tests F P,⟨?_,?_,?_⟩,?_⟩
  · change (Fintype.card ↥P : ℝ) ≤ _
    rwa [Fintype.card_coe]
  · intro i
    have hi := (h.bounded i.val (hz _ i.property)).scale (by norm_num : (0:ℝ) ≤ 1/4)
    exact (hi.mono (by linarith : (1/4:ℝ)*R ≤ R)).bound
  · have ht := ScaleBalance.union_bound μ P
      (fun z x => 4 < vnorm (combine F z *ᵥ u x))
      (fun z hm => single_test (h.bounded z (hz z hm)) hr hs (he _ (hz z hm)))
    have hp : (P.card:ℝ) ≤ exp (K^(b/4)) := hc.trans (exp_le_exp.mpr
      (rpow_le_rpow_of_exponent_le (by linarith [h.room.two]) (by linarith)))
    apply le_trans _ (hm.pencil_union hr h.log_le)
    apply le_trans _ (mul_le_mul_of_nonneg_right hp (by positivity))
    refine le_trans (prob_mono_on fun x hx hy => ?_) ht
    rw [tests_iff,not_and] at hy
    have hn := hy (hu x hx)
    push Not at hn
    exact hn
  · intro y hy
    exact hh y ((tests_iff _ _).mp hy).1 ((tests_iff _ _).mp hy).2

end LogRank.ScaleSlice
