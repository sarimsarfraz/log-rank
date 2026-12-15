module
public import LogRank.ScaleModel.Realify

/-! Combining real linear tests and counting their observations. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate


variable {U V Z I : Type} [Fintype U] [Fintype V] [Fintype Z] [Fintype I]
  {R D H m n : ℝ}

def GaugeSize (M : Gauge U) (R m : ℝ) : Prop :=
  (Fintype.card M.J:ℝ) ≤ m ∧ ∀ j, Op (M.B j) R

lemma GaugeSize.mono {M : Gauge U} (h : GaugeSize M R m) (hr : R ≤ D) (hm : m ≤ n) :
    GaugeSize M D n := ⟨h.1.trans hm,fun j => (h.2 j).mono hr⟩

lemma GaugeSize.cost {M : Gauge U} (h : GaugeSize M R m) (hm : log (2+m) ≤ n) :
    M.cost R n := ⟨(log_le_log (by positivity) (add_le_add_right h.1 _)).trans hm,
      fun j => (h.2 j).bound⟩

lemma gauge_lift {M : Gauge U} {u : U → ℝ} : M.admC (lift u) ↔ M.adm u := by
  simp only [Gauge.admC,Gauge.adm,cnorm_lift,mul_lift]

lemma gauge_scale {M : Gauge U} {u : U → ℂ} (h : M.admC u) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    M.admC (c • u) := by
  constructor
  · rw [cnorm_smul]
    exact (mul_le_of_le_one_left (cnorm_nn _) hc).trans h.1
  intro j
  rw [Matrix.mulVec_smul, cnorm_smul]
  exact (mul_le_of_le_one_left (cnorm_nn _) hc).trans (h.2 j)

lemma gauge_zero (M : Gauge U) : M.admC 0 := by simp [Gauge.admC,cnorm_zero]

def gaugeMerge (M N : Gauge U) : Gauge U where
  J := M.J ⊕ N.J
  E := Sum.elim M.E N.E
  ran j := by cases j <;> simp only [Sum.elim_inl,Sum.elim_inr] <;> infer_instance
  B := Sum.rec M.B N.B

lemma gaugeMerge_size {M N : Gauge U} (hm : GaugeSize M R m) (hn : GaugeSize N R n) :
    GaugeSize (gaugeMerge M N) R (m+n) := by
  constructor
  · change (Fintype.card (M.J ⊕ N.J):ℝ) ≤ _
    simpa only [Fintype.card_sum,Nat.cast_add] using add_le_add hm.1 hn.1
  · rintro (j|j)
    · exact hm.2 j
    · exact hn.2 j

lemma gaugeMerge_adm {M N : Gauge U} {u : U → ℝ} (hm : M.adm u) (hn : N.adm u) :
    (gaugeMerge M N).adm u := by
  refine ⟨hm.1,?_⟩
  rintro (j|j)
  · exact hm.2 j
  · exact hn.2 j

lemma gaugeMerge_admC {M N : Gauge U} {u : U → ℂ} (h : (gaugeMerge M N).admC u) :
    M.admC u ∧ N.admC u :=
  ⟨⟨h.1,fun j => h.2 (.inl j)⟩,⟨h.1,fun j => h.2 (.inr j)⟩⟩

def gaugeFamily (M : I → Gauge U) : Gauge U where
  J := Σ i, (M i).J
  E := fun j => (M j.1).E j.2
  B := fun j => (M j.1).B j.2

lemma gaugeFamily_size {M : I → Gauge U} (hm : ∀ i, GaugeSize (M i) R m) :
    GaugeSize (gaugeFamily M) R (Fintype.card I*m) := by
  refine ⟨?_,fun j => (hm j.1).2 j.2⟩
  change (Fintype.card (Σ i, (M i).J):ℝ) ≤ _
  simp only [Fintype.card_sigma,Nat.cast_sum]
  simpa only [sum_const,card_univ,nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun i _ => (hm i).1)

lemma gaugeFamily_adm {M : I → Gauge U} {u : U → ℝ}
    (hu : vnorm u ≤ 1) (h : ∀ i, (M i).adm u) : (gaugeFamily M).adm u :=
  ⟨hu,fun j => (h j.1).2 j.2⟩

lemma gaugeFamily_admC {M : I → Gauge U} {u : U → ℂ}
    (h : (gaugeFamily M).admC u) (i : I) : (M i).admC u :=
  ⟨h.1,fun j => h.2 ⟨i,j⟩⟩

def gaugeOne (A : Matrix Z U ℝ) (H : ℝ) : Gauge U where
  J := Unit
  E := fun _ => Z
  B := fun _ => H⁻¹ • A

lemma Op.divide {A : Matrix Z U ℝ} (h : Op A R) (hh : 1 ≤ H) : Op (H⁻¹ • A) R :=
  (h.scale (inv_nonneg.mpr (zero_le_one.trans hh))).mono
    (mul_le_of_le_one_left h.nn (inv_le_one_of_one_le₀ hh))

lemma gaugeOne_size {A : Matrix Z U ℝ} (h : Op A R) (hh : 1 ≤ H) :
    GaugeSize (gaugeOne A H) R 1 :=
  ⟨by change (Fintype.card Unit:ℝ) ≤ 1; simp,fun _ => h.divide hh⟩

lemma gaugeOne_adm {A : Matrix Z U ℝ} {u : U → ℝ}
    (hu : vnorm u ≤ 1) (hh : 0 < H) (ha : vnorm (A *ᵥ u) ≤ H) : (gaugeOne A H).adm u := by
  refine ⟨hu,fun _ => ?_⟩
  change vnorm ((H⁻¹ • A) *ᵥ u) ≤ 1
  rw [smul_mulVec,vnorm_scale,abs_of_pos (inv_pos.mpr hh)]
  exact (inv_mul_le_iff₀ hh).mpr (by simpa using ha)

lemma gaugeOne_admC {A : Matrix Z U ℝ} {u : U → ℂ} (hh : 0 < H) (h : (gaugeOne A H).admC u) :
    cnorm (opC A u) ≤ H := by
  have ht : cnorm (opC (H⁻¹ • A) u) ≤ 1 := h.2 ()
  rw [opC_scale,cnorm_real_smul,abs_of_pos (inv_pos.mpr hh),inv_mul_le_iff₀ hh,mul_one] at ht
  exact ht


def gaugePull (M : Gauge U) (B : Matrix U V ℝ) : Gauge V where
  J := M.J
  E := M.E
  B := fun j => M.B j * B

lemma gaugePull_size {M : Gauge U} {B : Matrix U V ℝ} (h : GaugeSize M R m) (hb : Op B D) :
    GaugeSize (gaugePull M B) (R*D) m :=
  ⟨h.1,fun j : M.J => (h.2 j).comp hb⟩

lemma gaugePull_adm {M : Gauge U} {B : Matrix U V ℝ} {v : V → ℝ}
    (hv : vnorm v ≤ 1) (h : M.adm (B *ᵥ v)) : (gaugePull M B).adm v := by
  refine ⟨hv,fun j : M.J => ?_⟩
  change vnorm ((M.B j * B) *ᵥ v) ≤ 1
  rw [← mulVec_mulVec]
  exact h.2 j

lemma gaugePull_admC {M : Gauge U} {B : Matrix U V ℝ} {v : V → ℂ}
    (hb : Op B 1) (h : (gaugePull M B).admC v) : M.admC (opC B v) := by
  refine ⟨(hb.lift.eval h.1).trans (by norm_num),fun j => ?_⟩
  change cnorm (opC (M.B j) (opC B v)) ≤ 1
  rw [← opC_mul]
  exact h.2 j

lemma gauge_real_op {A : Matrix Z U ℝ} (h : COp (A.map Complex.ofReal) R) : Op A R := by
  exact h.re

end LogRank.ScaleModel
