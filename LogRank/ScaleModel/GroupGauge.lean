module
public import LogRank.ScaleModel.SlotGauge

/-! Gauges for a repeated low tuple with one extra low input and a free high input. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate


open ScaleCuts
variable {U V G H Z : Type} [Fintype U] [Fintype V] [Fintype G] [Fintype H] [Fintype Z]
  {p : ℕ} {R P S M B m a K D C : ℝ} {L : ℕ}

/-- Extend an observation by a free identity leg. -/
def rightGauge (N : Gauge U) (G : Type) [Fintype G] : Gauge (U × G) where
  J := N.J
  E := fun j => N.E j × G
  B := fun j => N.B j ⊗ₖ (1 : Mat G)

lemma rightGauge_size {N : Gauge U} (hn : GaugeSize N R m) (G : Type) [Fintype G] :
    GaugeSize (rightGauge N G) R m := by
  refine ⟨hn.1,fun j : N.J => ?_⟩
  have h := (hn.2 j).kron (Op.one G)
  rw [mul_one] at h
  exact h

lemma rightGauge_adm {N : Gauge U} {u : U → ℝ} {g : G → ℝ}
    (hu : N.adm u) (hg : vnorm g ≤ 1) : (rightGauge N G).adm (prodVec u g) := by
  refine ⟨?_,fun j : N.J => ?_⟩
  · rw [vnorm_prod]
    exact (mul_le_of_le_one_right (vnorm_nn _) hg).trans hu.1
  · change vnorm ((N.B j ⊗ₖ (1 : Mat G)) *ᵥ prodVec u g) ≤ 1
    rw [kron_prodVec,one_mulVec,vnorm_prod]
    exact (mul_le_of_le_one_right (vnorm_nn _) hg).trans (hu.2 j)

lemma rightGauge_admC {N : Gauge U} {u : U → ℂ} {g : G → ℂ}
    (h : (rightGauge N G).admC (pair u g)) : N.admC ((cnorm g:ℂ) • u) := by
  constructor
  · rw [cnorm_real_smul,abs_of_nonneg (cnorm_nn _), mul_comm, ← cnorm_pair]
    exact h.1
  intro j
  have ht : cnorm (opC (N.B j ⊗ₖ (1 : Mat G)) (pair u g)) ≤ 1 := h.2 j
  rw [opC_kron,opC_one,cnorm_pair] at ht
  rw [Matrix.mulVec_smul,cnorm_real_smul,abs_of_nonneg (cnorm_nn _),mul_comm]
  exact ht

def groupPerm (U G H : Type) : (U × G) × H ≃ U × (H × G) :=
  (Equiv.prodAssoc _ _ _).trans ((Equiv.refl U).prodCongr (Equiv.prodComm G H))

def grouped (A : Matrix Z (U × (H × G)) ℝ) : Matrix Z ((U × G) × H) ℝ :=
  A * push (groupPerm U G H)

lemma Op.grouped {A : Matrix Z (U × (H × G)) ℝ} (ha : Op A R) :
    Op (ScaleModel.grouped A) R := ha.on_right (Op.push (groupPerm _ _ _).injective)

omit [Fintype Z] in
lemma grouped_apply (A : Matrix Z (U × (H × G)) ℝ) (u : U → ℝ) (v : H → ℝ) (g : G → ℝ) :
    slice (grouped A) (prodVec u g) *ᵥ v = slice A u *ᵥ prodVec v g := by
  rw [grouped, slice_apply, slice_apply, ← mulVec_mulVec]
  congr 1
  funext i
  rw [push_apply]
  change u i.1 * g i.2.2 * v i.2.1 = u i.1 * (v i.2.1 * g i.2.2)
  ring

omit [Fintype Z] in
lemma grouped_applyC (A : Matrix Z (U × (H × G)) ℝ) (u : U → ℂ) (v : H → ℂ) (g : G → ℂ) :
    cslice (grouped A) (pair u g) *ᵥ v = cslice A u *ᵥ pair v g := by
  rw [grouped, cslice_apply, cslice_apply, opC_mul]
  congr 1
  funext i
  rw [opC_push]
  change u i.1 * g i.2.2 * v i.2.1 = u i.1 * (v i.2.1 * g i.2.2)
  ring

def PurePair (z : Word U p × G → ℂ) : Prop :=
  ∃ (u : Word U p → ℂ) (g : G → ℂ), ProductWord u ∧ z = pair u g

omit [Fintype U] [Fintype G] in
lemma PurePair.scale {z : Word U p × G → ℂ} (h : PurePair z) (ha : 0 ≤ a) :
    PurePair ((a:ℂ) • z) := by
  obtain ⟨u,g,hp,rfl⟩ := h
  exact ⟨_,g,hp.scale ha,(pair_scale_left _ _ _).symm⟩

lemma cnorm_direction (g : G → ℂ) :
    ∃ g' : G → ℂ, cnorm g' ≤ 1 ∧ g = (cnorm g:ℂ) • g' := by
  by_cases hz : cnorm g = 0
  · exact ⟨0,by rw [cnorm_zero]; norm_num,by rw [cnorm_eq_zero.mp hz,smul_zero]⟩
  refine ⟨(cnorm g:ℂ)⁻¹ • g, ?_, ?_⟩
  · rw [cnorm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (cnorm_nn _),
      inv_mul_cancel₀ hz]
  · rw [smul_smul,mul_inv_cancel₀ (by exact_mod_cast hz),one_smul]

lemma purePair_accepted {A : Coeff p U H Z} {N : Gauge (Word U p)}
    (hn : TestsSlots N A P S M) {z : Word U p × G → ℂ}
    (h : (rightGauge N G).admC z) (hz : PurePair z) :
    ∃ (u : Word U p → ℂ) (g : G → ℂ),
      Accepted A (M*P) S u ∧ cnorm g ≤ 1 ∧ z = pair u g := by
  obtain ⟨u,g,hp,rfl⟩ := hz
  obtain ⟨w, hw, he⟩ := cnorm_direction g
  refine ⟨_, w, hn.accepted _ (rightGauge_admC h) (hp.scale (cnorm_nn _)),hw,?_⟩
  rw [pair_scale_left]
  conv_lhs => rhs; rw [he]
  ext i
  simp [pair,mul_left_comm]


variable {A : Coeff p U (H × G) Z}

structure AcceptedGroup (A : Coeff p U (H × G) Z) (P S B : ℝ)
    (z : Word U p × G → ℂ) : Prop where
  decomp : ∃ (u : Word U p → ℂ) (g : G → ℂ),
    Accepted A P S u ∧ cnorm g ≤ 1 ∧ z = pair u g
  value : COp (cslice (grouped (canonical A)) z) B

structure TestsGroup (N : Gauge (Word U p × G)) (A : Coeff p U (H × G) Z)
    (P S B M : ℝ) : Prop where
  actual : ∀ u g, vnorm u ≤ 1 → vnorm g ≤ 1 → Caps A u P S →
    Op (slice (grouped (canonical A)) (prodVec (power p u) g)) B →
      N.adm (prodVec (power p u) g)
  accepted : ∀ z, N.admC z → PurePair z → AcceptedGroup A (M*P) S (M*B) z

lemma group_gauge (hcov : Cover C L) (hK : 2 ≤ K) (hD : 1 ≤ D) (hR : 4 ≤ R)
    (ha : 0 < a) (ha' : a ≤ 1) (hlarge : (2+D+1/a+log (2*R))^L ≤ log K)
    (hU : (Fintype.card (Word U p):ℝ) ≤ K^D)
    (hH : ∀ i, i ≤ p → (Fintype.card (Word U i):ℝ)*Fintype.card (H × G) ≤ K^D)
    (hZ : ∀ i, i ≤ p → (Fintype.card (Word U i):ℝ)*Fintype.card Z ≤ K^D)
    (hG : (Fintype.card (Word U p × G) : ℝ) ≤ K^D)
    (hH' : (Fintype.card H:ℝ) ≤ K^D)
    (hp : 1 ≤ p) (hP : 1 ≤ P) (hS : 1 ≤ S) (hB : 1 ≤ B) (hA : Op (canonical A) R) :
    ∃ N : Gauge (Word U p × G), GaugeSize N R ((2^p+1) * exp (K^a)) ∧
      TestsGroup N A P S B (multiplier C D a) := by
  obtain ⟨N,hN,hslot⟩ := slot_gauge hcov hK hD hR ha ha' hlarge hU hH hZ hp hP hS hA
  have hZ' : (Fintype.card Z:ℝ) ≤ K^D := by
    simpa [Word,Fintype.card_fun] using hZ 0 (Nat.zero_le _)
  obtain ⟨T,hT,hgroup⟩ := pencil_gauge hcov hK hD hR ha ha' hlarge hG hH' hZ'
    hA.grouped hB
  refine ⟨gaugeMerge (rightGauge N G) T, ?_,⟨?_,?_⟩⟩
  · rw [add_mul,one_mul]
    exact gaugeMerge_size (rightGauge_size hN G) hT
  · intro u g hu hg hc hv
    have hh := rightGauge_adm (hslot.actual u hu hc) hg
    exact gaugeMerge_adm hh (hgroup.actual _ hh.1 hv)
  · intro z hz hprod
    obtain ⟨h1,h2⟩ := gaugeMerge_admC hz
    exact ⟨purePair_accepted hslot h1 hprod, hgroup.accepted _ h2⟩

end LogRank.ScaleModel
