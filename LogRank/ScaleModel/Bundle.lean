module
public import LogRank.ScaleModel.NoWitness

/-! Ungrouping low slots for extraction and grouping the complex witnesses again. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate


open ScaleCuts
namespace Channel
variable {X I Z : Type} [Fintype X] [Fintype I] [DecidableEq I] [Fintype Z] {p : ℕ}
  {P S B M R m K : ℝ} {μ : Law X}

def leg (T : Channel Z p) (a : Option (Fin p)) : Type :=
  Option.elim a T.J (fun _ => T.U)

instance legFin (T : Channel Z p) (a : Option (Fin p)) : Fintype (T.leg a) := by
  cases a <;> simp only [leg, Option.elim_none, Option.elim_some] <;> infer_instance

def slotsEquiv (T : Channel Z p) : (∀ a, T.leg a) ≃ T.Low :=
  Equiv.piOptionEquivProd.trans (Equiv.prodComm _ _)

abbrev Index (I : Type) (p : ℕ) := Σ _ : I, Option (Fin p)
abbrev Slot (T : I → Channel Z p) (a : Index I p) := (T a.1).leg a.2

def organize (T : I → Channel Z p) : (∀ a, Slot T a) ≃ (∀ i, (T i).Low) :=
  (Equiv.piCurry (fun i => (T i).leg)).trans (Equiv.piCongrRight (fun i => (T i).slotsEquiv))

def bundle (T : I → Channel Z p) : Matrix (∀ i, (T i).Low) (∀ a, Slot T a) ℝ :=
  push (organize T)

omit [Fintype Z] in
lemma bundle_op (T : I → Channel Z p) : Op (bundle T) 1 :=
  Op.push (organize T).injective

def groupedLow {𝕜 : Type} [CommMonoid 𝕜]
    (T : I → Channel Z p) (u : ∀ a, Slot T a → 𝕜) (i : I) (z : (T i).Low) :=
  (∏ j, u ⟨i,some j⟩ (z.1 j)) * u ⟨i,none⟩ z.2

omit [Fintype Z] [Fintype I] [DecidableEq I] in
lemma groupedLow_pure (T : I → Channel Z p) (u : ∀ a, Slot T a → ℂ) (i : I) :
    PurePair (groupedLow T u i) :=
  ⟨cword (fun j => u ⟨i,some j⟩),u ⟨i,none⟩,ProductWord.cword _,rfl⟩

omit [Fintype Z] [DecidableEq I] in
lemma groupedLow_product {𝕜 : Type} [CommMonoid 𝕜] (T : I → Channel Z p)
    (u : ∀ a, Slot T a → 𝕜) (z : ∀ i, (T i).Low) :
    product u ((organize T).symm z) = product (groupedLow T u) z := by
  rw [product,Fintype.prod_sigma,product]
  apply Fintype.prod_congr
  intro i
  rw [Fintype.prod_option,mul_comm]
  rfl

omit [Fintype Z] in
lemma bundle_apply (T : I → Channel Z p) (u : ∀ a, Slot T a → ℝ) :
    bundle T *ᵥ product u = product (groupedLow T u) := by
  funext z
  rw [bundle,push_apply]
  exact groupedLow_product _ _ _

omit [Fintype Z] in
lemma bundle_applyC (T : I → Channel Z p) (u : ∀ a, Slot T a → ℂ) :
    opC (bundle T) (product u) = product (groupedLow T u) := by
  funext z
  rw [bundle,opC_push]
  exact groupedLow_product _ _ _

def actualSlots (T : I → Channel Z p)
    (u : ∀ i, (T i).U → ℝ) (g : ∀ i, (T i).J → ℝ) :
    ∀ a, Slot T a → ℝ := fun
  | ⟨i,none⟩ => g i
  | ⟨i,some _⟩ => u i

omit [Fintype Z] [Fintype I] [DecidableEq I] in
lemma actualSlots_unit {T : I → Channel Z p}
    {u : ∀ i, (T i).U → ℝ} {g : ∀ i, (T i).J → ℝ}
    (hu : ∀ i, vnorm (u i) ≤ 1) (hg : ∀ i, vnorm (g i) ≤ 1) :
    ∀ a, vnorm (actualSlots T u g a) ≤ 1 := by
  rintro ⟨i,(_|_)⟩
  · exact hg i
  · exact hu i

omit [Fintype Z] [Fintype I] [DecidableEq I] in
lemma grouped_actual (T : I → Channel Z p)
    (u : ∀ i, (T i).U → ℝ) (g : ∀ i, (T i).J → ℝ) :
    groupedLow T (actualSlots T u g) = fun i => prodVec (power p (u i)) (g i) := rfl

end Channel
end LogRank.ScaleModel
