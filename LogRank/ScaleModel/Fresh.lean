module
public import LogRank.ScaleModel.JointDelta

/-! One simultaneous regularization of low groups and the corresponding output fields. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate


open ScaleCuts
variable {I X Z V : Type} [Fintype I] [Fintype X] [Fintype Z] [Fintype V]
  {p m : ℕ} {μ : Law X} {P S B D a R K r c : ℝ} {s : Stage}

lemma recenter_all {U : I → Type} [∀ i, Fintype (U i)] {f : ∀ i, X → U i → ℝ}
    (hr : s.RegSize r c a) (hI : (Fintype.card I:ℝ) ≤ a) (hg : 192/r ≤ log s.K)
    (hd : ∀ i, (Fintype.card (U i):ℝ)+1 ≤ s.K^s.D) (hb : ∀ i, Bdd μ (f i) 1) :
    ∃ ν, Shift μ ν (s.K^c) ∧ ∀ i, Recenter ν s.K r ((4*s.K^(-r/6))^2) (f i) := by
  obtain ⟨ν,hn,h⟩ := refresh (V := fun i => Option (U i))
    (u := fun i x => padVec (f i x)) s.reg hr hI (fun i => by simpa using hd i)
    (fun i x hx => padVec_unit (hb i x hx))
  exact ⟨ν,hn,fun i => ⟨(hb i).shift hn,h.scalar i,
    spread_of_pad s.hk hr.ha hg ((hb i).shift hn) (h.linear i)⟩⟩

lemma recenter_two {U : I → Type} [∀ i, Fintype (U i)]
    {f : ∀ i, X → U i → ℝ} {g : I → X → Z → ℝ}
    (hr : s.RegSize r c a) (hI : (2*Fintype.card I:ℝ) ≤ a) (hg : 192/r ≤ log s.K)
    (hd : ∀ i, (Fintype.card (U i):ℝ)+1 ≤ s.K^s.D)
    (he : (Fintype.card Z:ℝ)+1 ≤ s.K^s.D)
    (hb : ∀ i, Bdd μ (f i) 1) (hb' : ∀ i, Bdd μ (g i) 1) :
    ∃ ν, Shift μ ν (s.K^c) ∧
      (∀ i, Recenter ν s.K r ((4*s.K^(-r/6))^2) (f i)) ∧
      (∀ i, Recenter ν s.K r ((4*s.K^(-r/6))^2) (g i)) := by
  let T := Sum.elim U (fun _ : I => Z)
  let fi : ∀ i : I ⊕ I, Fintype (T i) := by
    rintro (i|i) <;> simp only [T,Sum.elim_inl,Sum.elim_inr] <;> infer_instance
  let h : ∀ i, X → T i → ℝ := fun i => match i with
    | .inl j => f j
    | .inr j => g j
  have hd' : ∀ i, (Fintype.card (T i):ℝ)+1 ≤ s.K^s.D := by
    rintro (i|i)
    · exact hd _
    · exact he
  have hh : ∀ i, Bdd μ (h i) 1 := by
    rintro (i|i)
    · exact hb _
    · exact hb' _
  obtain ⟨ν,hn,hr'⟩ := recenter_all (U := T) hr
    (by simpa [two_mul] using hI) hg hd' hh
  exact ⟨ν,hn,fun i => hr' (.inl i),fun i => hr' (.inr i)⟩

lemma finalRate_pos : 0 < finalRate := by norm_num [finalRate,base]
lemma finalRate_le : finalRate ≤ 1 := by norm_num [finalRate,base]

def finalNoise (K : ℝ) := 4*K^(-finalRate/6)

lemma finalNoise_pos (s : Stage) : 0 < finalNoise s.K :=
  mul_pos (by norm_num) (Real.rpow_pos_of_pos s.hk0 _)

lemma finalNoise_mean (s : Stage) : s.K^(-(base/128)) ≤ finalNoise s.K := by
  exact (Real.rpow_le_rpow_of_exponent_le s.hk'
    (by norm_num [finalRate,base] : -(base/128) ≤ -finalRate/6)).trans
    (le_mul_of_one_le_left (Real.rpow_nonneg s.hk0.le _) (by norm_num))

namespace Channel
variable {T : I → Channel Z p}
  {u : X → ∀ i, (T i).Low → ℂ} {w : X → ∀ i, (T i).H → ℂ}

lemma fresh (hr : s.RegSize finalRate (base/64) a)
    (hI : (2*Fintype.card I:ℝ) ≤ a) (hg : 192/finalRate ≤ log s.K)
    (hd : ∀ i, (Fintype.card (RealSpace (T i).Low):ℝ)+1 ≤ s.K^s.D)
    (he : (Fintype.card (RealSpace Z):ℝ)+1 ≤ s.K^s.D)
    (hu : ∀ x, 0 < μ x → ∀ i, (T i).tested P S B (u x i))
    (hw : ∀ i, CBdd μ (fun x => w x i) 1) (hB : 0 < B) :
    ∃ ν, Shift μ ν (s.K^(base/64)) ∧
      (∀ i, Recenter ν s.K finalRate ((finalNoise s.K)^2) (fun x => encode (u x i))) ∧
      (∀ i, Recenter ν s.K finalRate ((finalNoise s.K)^2) (scaled B (values T u w i))) := by
  apply recenter_two hr hI hg hd he
  · intro i x hx
    rw [encode_norm]
    exact (hu x hx i).unit
  · exact fun i => (output_bdd (fun x hx => hu x hx i) (hw i)).scaled hB

end Channel
end LogRank.ScaleModel
