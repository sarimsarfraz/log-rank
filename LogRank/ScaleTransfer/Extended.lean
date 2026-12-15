module

public import LogRank.ScaleTransfer.Price
public import LogRank.ScaleTransfer.Escape

/-!
# Extending the second input

The two copies record a signal and its price image. The extra scalar
makes the signal unit. Projection to the first copy recovers exactly
half the original vector.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {H G I J : Type} [Fintype H] [Fintype G] [Fintype J]
  {W : J → Type} [∀ j, Fintype (W j)] {N : Gauge (∀ i, W i)}
  {A : I → Matrix (∀ i, W i) H ℝ} {Y : Gauge G}
  {C : Matrix (∀ i, W i) (H × G) ℝ}
  {p : H → ℝ} {y : G → ℝ} {F R δ : ℝ} {B : Mat G}

abbrev Extended (G : Type) := G ⊕ (G ⊕ Unit)

def triple (x y : G → ℝ) (t : ℝ) : Extended G → ℝ :=
  Sum.elim x (Sum.elim y (fun _ => t))

def firstRead (G : Type) : Matrix G (Extended G) ℝ := pullM Sum.inl

def secondRead (G : Type) : Matrix G (Extended G) ℝ := pullM (fun i => Sum.inr (Sum.inl i))

lemma firstRead_apply (x y : G → ℝ) (t : ℝ) : firstRead G *ᵥ triple x y t = x := by
  rw [firstRead,pullM_mul]
  rfl

lemma secondRead_apply (x y : G → ℝ) (t : ℝ) : secondRead G *ᵥ triple x y t = y := by
  rw [secondRead,pullM_mul]
  rfl

lemma triple_dot (v : Extended G → ℝ) (x y : G → ℝ) (t : ℝ) :
    v ⬝ᵥ triple x y t = (firstRead G *ᵥ v) ⬝ᵥ x + (secondRead G *ᵥ v) ⬝ᵥ y +
      v (.inr (.inr ())) * t := by
  rw [firstRead,secondRead,pullM_mul,pullM_mul,add_assoc]
  simp [dotProduct,Fintype.sum_sum_type,triple]

lemma triple_norm (x y : G → ℝ) (t : ℝ) :
    vnorm (triple x y t)^2 = vnorm x^2 + vnorm y^2 + t^2 := by
  rw [vnorm_sq,triple_dot,firstRead_apply,secondRead_apply,vnorm_sq,vnorm_sq,sq]
  rfl

lemma firstRead_small (G : Type) [Fintype G] : Small (firstRead G) := by
  intro v
  rw [firstRead,pullM_mul]
  conv_rhs => rw [dotProduct,Fintype.sum_sum_type]
  exact le_add_of_nonneg_right (dot_nn (v ∘ Sum.inr))

def extGraph (B : Mat G) : Set (Extended G → ℝ) :=
  {x | secondRead G *ᵥ x = B *ᵥ (firstRead G *ᵥ x)}

def point (B : Mat G) (y : G → ℝ) : Extended G → ℝ :=
  (1/2:ℝ) • triple y (B *ᵥ y) (√(4-vnorm y^2-vnorm (B *ᵥ y)^2))

lemma point_first (B : Mat G) (y : G → ℝ) : firstRead G *ᵥ point B y = (1/2:ℝ) • y := by
  rw [point,mulVec_smul,firstRead_apply]

lemma point_member (B : Mat G) (y : G → ℝ) : point B y ∈ extGraph B := by
  change secondRead G *ᵥ point B y = _
  rw [point_first,point,mulVec_smul,secondRead_apply,mulVec_smul]

lemma point_unit (hy : vnorm y ≤ 1) (hb : vnorm (B *ᵥ y) ≤ 1) :
    vnorm (point B y) = 1 := by
  have he : 0 ≤ 4-vnorm y^2-vnorm (B *ᵥ y)^2 := by
    nlinarith only [hy,hb,vnorm_nn y,vnorm_nn (B *ᵥ y)]
  have hh : vnorm (point B y)^2 = 1 := by
    rw [point,vnorm_scale,mul_pow,sq_abs,triple_norm,sq_sqrt he]
    ring
  nlinarith only [hh,vnorm_nn (point B y)]

def moreGauge (Y : Gauge G) : Gauge (Extended G) where
  J := Y.J
  E := Y.E
  B j := Y.B j * firstRead G

def moreC (C : Matrix (∀ i, W i) (H × G) ℝ) :
    Matrix (∀ i, W i) (H × Extended G) ℝ :=
  C * ((1 : Mat H) ⊗ₖ firstRead G)

omit [Fintype J] [∀ j, Fintype (W j)] in
lemma moreC_prod (C : Matrix (∀ i, W i) (H × G) ℝ) (x : H → ℝ) (v : Extended G → ℝ) :
    moreC C *ᵥ prodVec x v = C *ᵥ prodVec x (firstRead G *ᵥ v) := by
  rw [moreC,← mulVec_mulVec,kron_prod,one_mulVec]

omit [Fintype J] [∀ j, Fintype (W j)] in
lemma moreC_point (C : Matrix (∀ i, W i) (H × G) ℝ)
    (B : Mat G) (x : H → ℝ) (y : G → ℝ) :
    moreC C *ᵥ prodVec x (point B y) = (1/2:ℝ) • (C *ᵥ prodVec x y) := by
  rw [moreC_prod,point_first,← mulVec_smul]
  congr 1
  simpa only [one_smul,one_mul] using prodVec_scale 1 (1/2) x y

lemma Pass.point (B : Mat G) (h : Pass N C δ p y) (hd : 0 ≤ δ) :
    Pass N (moreC C) δ p (point B y) := by
  rw [Pass,moreC_point,lift_smul]
  refine (Tests.scale h _).mono ?_
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by norm_num)]
  linarith

lemma adm_project {v : Extended G → ℝ} (h : (moreGauge Y).adm v) :
    Y.adm (firstRead G *ᵥ v) := by
  refine ⟨(sqrt_le_sqrt (firstRead_small G v)).trans h.1,fun j => ?_⟩
  rw [mulVec_mulVec]
  exact h.2 j

lemma point_adm (hy : Y.adm y) (hb : vnorm (B *ᵥ y) ≤ 1) :
    (moreGauge Y).adm (point B y) := by
  refine ⟨(point_unit hy.1 hb).le,fun j => ?_⟩
  change Y.J at j
  change vnorm ((Y.B j * firstRead G) *ᵥ point B y) ≤ 1
  rw [← mulVec_mulVec,point_first,mulVec_smul,vnorm_scale,abs_of_pos (by norm_num)]
  linarith only [hy.2 j]

lemma MapBounds.more (hR : 0 ≤ R) (h : MapBounds A Y C R) :
    MapBounds A (moreGauge Y) (moreC C) R := by
  refine ⟨h.first,fun j v => ?_,fun v => ?_⟩
  · change Y.J at j
    change vnorm ((Y.B j * firstRead G) *ᵥ v) ≤ _
    rw [← mulVec_mulVec]
    exact (h.second j _).trans (mul_le_mul_of_nonneg_left
      (sqrt_le_sqrt (firstRead_small G v)) hR)
  rw [moreC,← mulVec_mulVec]
  have h1 : Small (1 : Mat H) := fun v => by rw [one_mulVec]
  exact (h.output _).trans (mul_le_mul_of_nonneg_left
    (sqrt_le_sqrt (small_kron h1 (firstRead_small G) v)) hR)

end LogRank.ScaleTransfer.Coord
