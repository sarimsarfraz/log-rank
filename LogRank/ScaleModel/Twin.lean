module
public import LogRank.ScaleModel.Primitives

/-! Splitting any output into at most two primitive channels. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker


open ScaleAffine ScaleTransfer ScaleCuts
variable {X Z U I J : Type} [Fintype X] [Fintype Z] [Fintype U]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {μ ν : Law X} {b : ReplaceData} {T : Tape X Z b.p} {C : Chart X Z b.p}
  {D : Scenario T C} {G R τ δ κ ε : ℝ}

def Binary (p : TwinField X Z → Prop) (B : ℝ) (f : TwinField X Z) : Prop :=
  ∃ g h : TwinField X Z, ∃ c : ℝ, p g ∧ p h ∧ |c| ≤ B ∧ f = g + c • h

omit [Fintype X] [Fintype Z] in
lemma Binary.single {p : TwinField X Z → Prop} {f : TwinField X Z} {B : ℝ}
    (hf : p f) (hb : 0 ≤ B) : Binary p B f :=
  ⟨f,f,0,hf,hf,by simpa using hb,by simp⟩

namespace Scenario
variable (D)

def localPart (t : Role T.Labels C.H) (x : X) :=
  if t.active then D.Y.f x else D.fields.eval t x

def remotePart (t : Role T.Labels C.H) (x y : X) :=
  if t.active then C.map x *ᵥ (t.partner (D.r y) (D.w y)) else 0

def twin (t : Role T.Labels C.H) (x y : X) :=
  D.localPart t x + b.B₀ • D.remotePart t x y

omit [Fintype X] [Fintype Z] in
lemma twin_diag (t : Role T.Labels C.H) (x : X) : D.twin t x x = D.fields.eval t x := by
  cases t <;> simp [twin,localPart,remotePart,Role.active,Role.partner,fields,Fields.eval,full,baseValue]

variable {D}
namespace Prepared
variable (h : D.Prepared μ G) (q : b.Checks G R τ δ κ ε)
include h q

lemma local_primitive {t : Role T.Labels C.H} (ht : t.valid) :
    D.Primitive μ G (fun x _ => D.localPart t x) := by
  by_cases ha : t.active
  · simp only [localPart,ite_eq_left ha]
    obtain ⟨hu,hv⟩ := YReads q D μ
    exact h.low_primitive q h.valid.Y hu hv
  · simp only [localPart,ite_eq_right ha]
    cases t with
    | F | G => exact absurd trivial ha
    | fixed y => exact h.fixed_primitive q h.valid.chart (activeRead q D μ) ht
    | old i =>
      rcases i with _|⟨i,y⟩
      · obtain ⟨hu,hv⟩ := lowReads q D μ
        exact h.low_primitive q h.valid.low hu hv
      · exact h.fixed_primitive q (h.valid.records i) (recordRead q D μ i) y.property

lemma local_bound {t : Role T.Labels C.H} (ht : t.valid) :
    Bdd μ (D.localPart t) b.B₁ := by
  intro x hx
  unfold localPart
  split
  · exact h.valid.Y.bound x hx
  · exact h.valid.bdd q.B1' ht x hx

lemma twin_binary {t : Role T.Labels C.H} (ht : t.valid) :
    Binary (D.Primitive μ G) (2*b.B₀) (D.twin t) := by
  have hb := q.B0X.nn
  have hl := h.local_primitive q ht
  by_cases ha : t.active
  · cases t with
    | F =>
      refine ⟨_,_,b.B₀,hl,h.high_primitive q h.valid.combined (bothRead q D μ),
        by rw [abs_of_nonneg hb]; linarith,?_⟩
      funext x y
      simp only [twin,remotePart,ite_eq_left ha,Role.partner,Pi.add_apply,Pi.smul_apply]
    | G =>
      refine ⟨_,_,2*b.B₀,hl,h.high_primitive q h.valid.half (halfRead q D μ),
        by rw [abs_of_nonneg (by positivity)],?_⟩
      funext x y
      simp only [twin,remotePart,ite_eq_left ha,Role.partner,Pi.add_apply,Pi.smul_apply,
        Matrix.mulVec_smul,smul_smul]
      congr 2
      ring
    | old | fixed => exact False.elim ha
  · have he : D.twin t = fun x _ => D.localPart t x := by
      funext x y
      simp [twin,remotePart,ha]
    rw [he]
    exact Binary.single hl (by positivity)

end Prepared
end Scenario
end LogRank.ScaleModel
