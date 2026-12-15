module

public import LogRank.ScaleTransfer.Witness

/-! Numerical and pointwise hypotheses for the readout. -/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {H G I J : Type} [Fintype H] [Fintype G] [Fintype I] [Fintype J]
  {W : J → Type} [∀ j, Fintype (W j)] {N : Gauge (∀ i, W i)}
  {A : I → Matrix (∀ i, W i) H ℝ} {Y : Gauge G}
  {C : Matrix (∀ i, W i) (H × G) ℝ} {Q : Set (G → ℝ)}
  {p : H → ℝ} {q : G → ℝ} {F M R : ℝ}
  {b ℓ g g' s t : ℕ} {V : Mat (Fin b → ∀ i, W i)} {O : Mat (Fin ℓ → ∀ i, W i)}

structure DivisionFit (F M R : ℝ) (b ℓ g g' s t : ℕ) : Prop where
  slack : gap ≤ F
  op : 1 ≤ R
  size : F*R ≤ M-1
  step : 0 < b
  length : 0 < ℓ
  groups : F^2 ≤ (g+1:ℝ)
  groups' : gap^2 ≤ (g'+1:ℝ)
  left : 2*ℓ*g ≤ s
  right : 2*ℓ*g' ≤ t
  threshold : DivSize M b ℓ

lemma DivisionFit.slack_ge (h : DivisionFit F M R b ℓ g g' s t) : 1 ≤ F :=
  (by norm_num [gap] : 1 ≤ gap).trans h.slack

lemma DivisionFit.slack_le (h : DivisionFit F M R b ℓ g g' s t) : F ≤ M :=
  (le_mul_of_one_le_right (zero_le_one.trans h.slack_ge) h.op).trans
    (h.size.trans (by linarith))

lemma DivisionFit.op_le (h : DivisionFit F M R b ℓ g g' s t) : R ≤ M :=
  (le_mul_of_one_le_left (zero_le_one.trans h.op) h.slack_ge).trans
    (h.size.trans (by linarith))

lemma DivisionFit.radius (h : DivisionFit F M R b ℓ g g' s t) : 2 ≤ M :=
  (by norm_num [gap] : 2 ≤ gap).trans (h.slack.trans h.slack_le)

/-- Uniform bounds on the real operators used in the readout. -/
structure MapBounds (A : I → Matrix (∀ i, W i) H ℝ) (Y : Gauge G)
    (C : Matrix (∀ i, W i) (H × G) ℝ) (R : ℝ) : Prop where
  first : ∀ i, Bound (A i) R
  second : ∀ j, Bound (Y.B j) R
  output : Bound C R

/-- One supported label and its price certificate. The set Q contains
all supported second inputs, so the graph condition is simultaneous. -/
structure Scored (N : Gauge (∀ i, W i)) (A : I → Matrix (∀ i, W i) H ℝ)
    (Y : Gauge G) (C : Matrix (∀ i, W i) (H × G) ℝ) (F : ℝ)
    (Q : Set (G → ℝ)) (p : H → ℝ) (q : G → ℝ) : Prop where
  left : vnorm p = 1
  right : vnorm q = 1
  member : q ∈ Q
  tests : firstTests N A p (1/F)
  adm : Y.adm q
  certificate : ∃ w r c d, N.adm (product w) ∧ 0 ≤ r ∧ r ≤ 1 ∧ 1/3 ≤ c ∧
    vnorm d ≤ 100 ∧ q ⬝ᵥ d = 0 ∧ Cap N A Y F (target C w r) ∧
    ∀ y ∈ Q, Graph p q (target C w r) d c y

lemma Scored.insert (a : Scored N A Y C F Q p q)
    (h : DivisionFit F M R b ℓ g g' s t) (hm : MapBounds A Y C R)
    (hv : ProductFilter N M b V) (ho : ProductFilter N M ℓ O) :
    ∃ z, InsertionData (firstList A V F) (observations Y b) p q F gap M
      (firstAtoms N A F) (secondAtoms Y) g g' s t ℓ z ∧
      ∃ u, cnorm u ≤ 2*3^ℓ ∧ ∀ (x : H → ℝ) (y : G → ℝ), y ∈ Q →
        lift (measured C O x y) ⬝ᵥ u =
          (pair (lift x) (lift y) ⬝ᵥ z + pair (lift x) (lift y) ⬝ᵥ pair (lift p) (lift q))^ℓ := by
  obtain ⟨w,r,c,d,hw,hr,hr',hc,hd,he,hcap,hgraph⟩ := a.certificate
  obtain ⟨u,hu,hh⟩ := witness_source (p := p) (q := q) (d := d) (C := C) ho hw hr hr' hc
  have hf : 0 < F := gap_pos.trans_le h.slack
  have hR : 0 ≤ R := zero_le_one.trans h.op
  have hM : F*R ≤ M := h.size.trans (by linarith)
  refine ⟨lift (defect p (target C w r) d c),?_,u,hu,fun x y hy => hh x y (hgraph y hy)⟩
  exact ⟨⟨h.step,a.left,h.radius,h.slack_le,h.groups,
      first_bound hv h.step h.slack_ge h.op hM hm.first,first_phases _ _ _⟩,
    ⟨h.step,a.right,h.radius,h.slack.trans h.slack_le,h.groups',
      second_bound Y h.op h.op_le hm.second b,second_phases _⟩,
    h.length,h.left,h.right,h.threshold,
    defect_size a.left hd hc (target_bound hR hm.output hr hr' hw) h.op
      ((mul_le_mul_of_nonneg_right h.slack hR).trans hM),
    defect_test hcap hf a.left a.tests a.right hd he hc⟩

end LogRank.ScaleTransfer.Coord
