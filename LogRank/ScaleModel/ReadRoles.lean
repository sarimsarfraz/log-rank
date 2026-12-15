module
public import LogRank.ScaleModel.Prepared

/-! Every role, including an arbitrary fixed insertion, is observable at the common rate. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker


open ScaleTransfer ScaleCuts ScaleAffine
variable {X Z U H I J : Type} [Fintype X] [Fintype Z] [Fintype U] [Fintype H]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {μ ν : Law X} {b : ReplaceData} {T : Tape X Z b.p} {C : Chart X Z b.p}
  {D : Scenario T C} {G R τ δ κ ε : ℝ}

def Loose {A : Type} : Role A H → Prop
  | .fixed y => vnorm y ≤ 2
  | _ => True

lemma loose_valid {A : Type} {t : Role A H} (h : t.valid) : Loose t := by
  cases t with
  | fixed y => exact (show vnorm y ≤ 1 from h).trans (by norm_num)
  | _ => trivial

namespace Scenario

abbrev legible (D : Scenario T C) (μ : Law X) (G : ℝ) (u : X → Z → ℝ) :=
  Readable μ D.pack (b.largeBase G) (b.p+1) (b.p+2) u

namespace Prepared
variable (h : D.Prepared μ G) (q : b.Checks G R τ δ κ ε)
include q

lemma apply_coeff {A : Coeff b.p U H Z} {u : X → U → ℝ} {v : X → H → ℝ}
    (ha : Op (canonical A) (b.P*b.S^b.p)) (hu : D.Reads μ G u) (hv : D.Reads μ G v) :
    D.legible μ G (value A u v) := by
  have he : Op (canonical A) ((b.largeBase G)^1) := by
    rw [pow_one]
    exact ha.mono (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (zero_le_one.trans q.hP) q.G1)
      (pow_nonneg (zero_le_one.trans q.hS) _))
  have hr := (hu.power b.p).pair hv
  simp only [mul_one] at hr
  apply (hr.output he).congr
  intro x _
  rw [← slice_apply,← atPower,canonical_power]
  rfl

lemma unscale {f : X → Z → ℝ} (hf : D.Reads μ G (fun x => b.B₁⁻¹ • f x)) :
    D.legible μ G f := by
  let e := fun z : Z => (fun _ : Fin b.p => (),z)
  have he := (Op.push (f := e) (fun _ _ h => congrArg Prod.snd h)).transpose
  have hh : Op (b.B₁ • (push e)ᵀ) ((b.largeBase G)^1) := by
    rw [pow_one]
    exact (he.scale q.B1X.nn).mono (by rw [mul_one]; exact (q.X_le_G q.B1X (by omega)).trans q.GY)
  have h1 := D.consts μ q (fun _ : Unit => 1) (by norm_num [vnorm,dotProduct])
  have hr := (h1.power b.p).pair hf
  simp only [mul_one] at hr
  apply (hr.output hh).congr
  intro x _
  rw [smul_mulVec]
  have hb := zero_lt_one.trans_le q.B1
  funext z
  simp only [Pi.smul_apply,push_tr_apply,e,prodVec,smul_eq_mul,power_apply,prod_const_one,
    one_mul,mul_inv_cancel_left₀ hb.ne']

include h
lemma role {t : Role T.Labels C.H} (ht : Loose t) :
    D.legible μ G (D.fields.eval t) := by
  cases t with
  | F => exact unscale q (D.reads μ q (.inr 4))
  | G => exact unscale q (D.reads μ q (.inr 5))
  | fixed y =>
    exact apply_coeff q h.valid.chart.raw (activeRead q D μ) (h.src.const y ht)
  | old i =>
    rcases i with _|⟨i,y⟩
    · obtain ⟨hu,hh⟩ := lowReads q D μ
      exact (apply_coeff q h.valid.low.raw hu hh).congr
        (fun x hx => (h.valid.low.eq x hx).symm)
    · exact apply_coeff q (h.valid.records i).raw (recordRead q D μ i)
        (h.src.const y.val (y.property.trans (by norm_num)))

lemma norm_role {t : Role T.Labels C.H} (ht : t.valid) :
    D.legible μ G (D.normalized t) := by
  have hb := zero_lt_one.trans_le q.B1
  exact (h.role q (loose_valid ht)).scale
    (by rw [abs_of_pos (inv_pos.mpr hb)]; exact inv_le_one_of_one_le₀ q.B1)

lemma stable_words (hn : Shift μ ν (b.s.K^b.late))
    (hm : Fintype.card I + Fintype.card J ≤ b.m)
    {f : I → Role T.Labels C.H} {g : J → Role T.Labels C.H}
    (hf : ∀ i, Loose (f i)) (hg : ∀ j, Loose (g j))
    {A : Matrix (J → Z) (I → Z) ℝ} (ha : Small A) :
    |observed ν D.fields A f g - observed μ D.fields A f g| ≤ R*R*(2*κ) := by
  have h1 (n : ℕ) (hn : n ≤ b.m) : n*(b.p+1) ≤ b.length ∧ n*(b.p+2) ≤ b.m*(b.p+2) :=
    ⟨Nat.mul_le_mul (by omega) (by omega),Nat.mul_le_mul_right _ hn⟩
  obtain ⟨hI,hI'⟩ := h1 (Fintype.card I) (by omega)
  obtain ⟨hJ,hJ'⟩ := h1 (Fintype.card J) (by omega)
  exact h.src.stable q (Readable.product (fun j => h.role q (hg j)))
    (Readable.product (fun i => h.role q (hf i))) hJ hJ' hI hI' hn (Op.of_small ha)

end Prepared
end Scenario
end LogRank.ScaleModel
