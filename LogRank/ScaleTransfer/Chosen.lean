module

public import LogRank.ScaleTransfer.Extended

/-!
# From price data to the division certificate

After inserting the price image the supported vectors lie on one
linear graph. The error vector realizes the desired identity on the
whole graph, even if the graph was chosen using just the finite signals.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {H G I J : Type} [Fintype H] [Fintype G] [Fintype J]
  {W : J → Type} [∀ j, Fintype (W j)] {N : Gauge (∀ i, W i)}
  {A : I → Matrix (∀ i, W i) H ℝ} {Y : Gauge G}
  {C : Matrix (∀ i, W i) (H × G) ℝ} {w : ∀ j, W j → ℝ}
  {p : H → ℝ} {y : G → ℝ} {F R r : ℝ} {B : Mat G} {n : ℕ}

lemma more_target (C : Matrix (∀ i, W i) (H × G) ℝ)
    (w : ∀ j, W j → ℝ) (r : ℝ) (x : H → ℝ) (v : Extended G → ℝ) :
    prodVec x v ⬝ᵥ target (moreC C) w r =
      prodVec x (firstRead G *ᵥ v) ⬝ᵥ target C w r := by
  rw [target_dot,target_dot,moreC_prod]

lemma Cap.more (h : Cap N A Y F (target C w r)) :
    Cap N A (moreGauge Y) F (target (moreC C) w r) := by
  intro x v hx ht hv
  rw [more_target]
  exact h x _ hx ht (adm_project hv)

def priceSource (B : Mat G) (z b : G → ℝ) : Extended G → ℝ :=
  triple (z - Bᵀ *ᵥ b) b 0

lemma priceSource_norm {z b : G → ℝ}
    (hz : vnorm (z - Bᵀ *ᵥ b) ≤ 1) (hb : vnorm b ≤ 1) :
    vnorm (priceSource B z b) ≤ 2 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [priceSource,triple_norm]
  nlinarith only [hz,hb,vnorm_nn b,vnorm_nn (z - Bᵀ *ᵥ b)]

lemma priceSource_dot {v : Extended G → ℝ} (hv : v ∈ extGraph B)
    (z b : G → ℝ) :
    v ⬝ᵥ priceSource B z b = (firstRead G *ᵥ v) ⬝ᵥ z := by
  change secondRead G *ᵥ v = B *ᵥ (firstRead G *ᵥ v) at hv
  rw [priceSource,triple_dot,hv,dotProduct_sub,mul_zero,add_zero,dotProduct_comm (B *ᵥ _),
    mv_dot,transpose_transpose,dotProduct_comm b,sub_add_cancel]

lemma score_graph {u q : G → ℝ} {c : ℝ}
    (hu : vnorm u ≤ 2) (hq : vnorm q = 1)
    (hc : 1/3 ≤ c) (he : q ⬝ᵥ u = c) :
    vnorm (c⁻¹ • u - q) ≤ 100 ∧ q ⬝ᵥ (c⁻¹ • u - q) = 0 := by
  constructor
  · refine (vnorm_sub _ _).trans ?_
    rw [vnorm_scale,hq]
    linarith only [mul_le_mul (inv_score hc).2 hu (vnorm_nn _) (by norm_num)]
  rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,he,← vnorm_sq,hq,
    inv_mul_cancel₀ (inv_score hc).1.ne',one_pow,sub_self]

/-- Pointwise data before choosing one common list of prices. -/
structure Chosen (N : Gauge (∀ i, W i)) (A : I → Matrix (∀ i, W i) H ℝ)
    (Y : Gauge G) (C : Matrix (∀ i, W i) (H × G) ℝ) (F : ℝ)
    (p : H → ℝ) (y : G → ℝ) : Prop where
  left : vnorm p = 1
  tests : firstTests N A p (1/F)
  adm : Y.adm y
  witness : ∃ w r, N.adm (product w) ∧ 0 ≤ r ∧ r ≤ 1 ∧
    2/3 ≤ prodVec p y ⬝ᵥ target C w r ∧ Cap N A Y F (target C w r) ∧
    ∀ v, Y.adm v → |prodVec p v ⬝ᵥ target C w r| ≤ 1

theorem Chosen.score (hR : 1 ≤ R) (hm : MapBounds A Y C R)
    (hn : 4*R^2 ≤ (n:ℝ)) (a : Chosen N A Y C F p y) :
    ∃ t : Fin n → Option Y.J, Scored N A (moreGauge Y) (moreC C) F
      (extGraph (priceMap Y t)) p (point (priceMap Y t) y) := by
  obtain ⟨w,r,hw,hr,hr',hs,hcap,hfixed⟩ := a.witness
  let z := slice p (target C w r)
  have hz : vnorm z ≤ R := (slice_bound a.left _).trans
    (target_bound (zero_le_one.trans hR) hm.output hr hr' hw)
  have hz' : ∀ v, Y.adm v → |v ⬝ᵥ z| ≤ 1 := fun v hv => by
    rw [show z = _ from rfl,← slice_dot]
    exact hfixed v hv
  obtain ⟨t,b,hb,hb'⟩ := choose_price hR hm.second hz' hz hn
  have hn' : 0 < (n:ℝ) := by nlinarith only [hR,hn]
  let B := priceMap Y t
  have hB := priceMap_unit t hn' a.adm
  have hq := point_unit a.adm.1 hB
  let c := (1/2:ℝ)*(y ⬝ᵥ z)
  rw [slice_dot] at hs
  have hc : 1/3 ≤ c := by unfold c z; linarith only [hs]
  let u := priceSource B z b
  have he : point B y ⬝ᵥ u = c := by
    rw [show u = _ from rfl,priceSource_dot (point_member B y),point_first,
      smul_dotProduct,smul_eq_mul]
  obtain ⟨hd,ho⟩ := score_graph (priceSource_norm hb' hb) hq hc he
  refine ⟨t,a.left,hq,point_member _ _,a.tests,point_adm a.adm hB,w,r,c,_,hw,hr,hr',hc,
    hd,ho,hcap.more,?_⟩
  intro v hv
  rw [Graph,dotProduct_sub,dotProduct_smul,smul_eq_mul,sub_add_cancel,priceSource_dot hv,
    ← slice_dot p v,more_target,slice_dot]

end LogRank.ScaleTransfer.Coord
