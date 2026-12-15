module
public import LogRank.Charts.Entries
public import LogRank.GroupFourier.Rank
public import LogRank.UnitaryBasis
public import Mathlib.Data.Matrix.Block

/-! A unitary model of degree at most the real rank of a sign product. -/
@[expose] public section
noncomputable section
namespace LogRank.Charts
open Finset Matrix Module
open scoped Classical

open GroupEntropy GroupEntropy.Table
open scoped ComplexConjugate

variable {G A : Type} [Group G] [Fintype G] [Fintype A] (P : Table G A) (f : G → Bool)

abbrev Indices := Σ a : P.active (value f), Fin (P.dim a.val)

def model : URep G (Indices P f) where
  mat :=
    { toFun := fun g => blockDiagonal' fun a : P.active (value f) => (P.rep a.val).mat g
      map_one' := by
        simp only [map_one]
        exact blockDiagonal'_one
      map_mul' := by
        intro g h
        simp only [map_mul]
        exact blockDiagonal'_mul
          (fun a : P.active (value f) => (P.rep a.val).mat g)
          (fun a : P.active (value f) => (P.rep a.val).mat h) }
  inv := by
    intro g
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, URep.inv, blockDiagonal'_conjTranspose]

lemma degree : Fintype.card (Indices P f) ≤ (productMatrix f).rank := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [← sum_subtype (P.active (value f)) (fun _ => Iff.rfl) P.dim]
  exact P.degree_le_real_rank f

lemma model_entry (a : A) (ha : a ∈ P.active (value f)) (i j : Fin (P.dim a)) :
    (fun x => (P.rep a).mat x i j) ∈ entries (model P f).mat := by
  let a' : P.active (value f) := ⟨a,ha⟩
  have h := entry (model P f).mat ⟨a',i⟩ ⟨a',j⟩
  simpa only [model, MonoidHom.coe_mk, OneHom.coe_mk, blockDiagonal'_apply_eq, a'] using h

lemma in_model : value f ∈ entries (model P f).mat := by
  have he : value f = ∑ a, P.component a (value f) := by
    ext g
    rw [Finset.sum_apply,P.sum_component]
  apply (congrArg (fun u => u ∈ entries (model P f).mat) he).mpr
  apply Submodule.sum_mem
  intro a _
  rw [component_apply]
  by_cases h : P.hat a (value f) = 0
  · rw [h,map_zero]
    exact Submodule.zero_mem _
  have ha : a ∈ P.active (value f) := mem_filter.mpr ⟨mem_univ _,h⟩
  have h' : P.expand a (P.hat a (value f)) =
      ∑ i : P.Coords a, ((P.hat a (value f)) i / P.rootDim a) •
        (fun g => (P.rep a).mat g i.2 i.1) := by
    ext g
    simp only [expand_coord, feat_apply, map_div₀, Complex.conj_ofReal, starRingEnd_self_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact sum_congr rfl fun _ _ => by ring
  rw [h']
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (model_entry P f a ha i.2 i.1)

end LogRank.Charts
