module
public import LogRank.ClassicalDegree.Pair

/-!
# The single-pair unitary cases

The two- and three-dimensional forms use an embedded SL₂ over the
fixed subfield. No assumption on the size of this subfield or its
index in the underlying field is needed.
-/

@[expose] public section
noncomputable section
namespace LogRank.ClassicalDegree
open Subgroup Real
open scoped Classical Matrix MatrixGroups commutatorElement

variable {n t F ι : Type} [Fintype n] [DecidableEq n] [Fintype t] [DecidableEq t]
  [Field F] [Fintype ι] [DecidableEq ι]

open Matrix

variable {σ : F →+* F} {c d : F}

omit [Fintype t] [DecidableEq t] in
lemma pair_line (hs : Function.Involutive σ) (hd : d ≠ 0) (hz : σ (c*d) = -(c*d))
    (h : (t → F) → (t → F) → F) (x y : Index (Fin 1) t → F) :
    hermitian σ c h x y = c*d * (σ (left x 0) * (right y 0/d) -
      σ (right x 0/d) * left y 0) + h (tail x) (tail y) := by
  have hm (u v : F) : c * (σ u * v) = c*d * (σ u * (v/d)) := by field_simp
  unfold hermitian pair dotProduct
  rw [Fintype.sum_unique,Fintype.sum_unique]
  change c * (σ (left x 0) * right y 0) + σ (c * (σ (left y 0) * right x 0)) + _ = _
  rw [hm,hm,map_mul,hz,map_mul,hs]
  ring

lemma pair_det (A : SL(2,↥(fixed σ))) (x y u v : F) :
    σ ((A 0 0).val*x + (A 0 1).val*y) * ((A 1 0).val*u + (A 1 1).val*v) -
    σ ((A 1 0).val*x + (A 1 1).val*y) * ((A 0 0).val*u + (A 0 1).val*v) =
      σ x * v - σ y * u := by
  have h (a : fixed σ) : σ a.val = a.val := a.property
  have hd : (A 0 0).val * (A 1 1).val - (A 0 1).val * (A 1 0).val = (1:F) :=
    congrArg Subtype.val ((det_fin_two A.val).symm.trans A.property)
  simp only [map_add,map_mul,h]
  linear_combination (σ x * v - σ y * u) * hd

lemma line_mem (hs : Function.Involutive σ) (hd : d ≠ 0) (hz : σ (c*d) = -(c*d))
    (h : (t → F) → (t → F) → F) (A : SL(2,↥(fixed σ))) :
    line hd σ A ∈ unitary (Fin 1) σ c h := by
  intro x y
  rw [pair_line hs hd hz,pair_line hs hd hz,line_left,line_left,line_right,line_right,
    line_tail,line_tail,pair_det]

theorem unitary_one_order [Finite F] (hs : Function.Involutive σ) (hn : σ ≠ RingHom.id F)
    (ht : Fintype.card t ≤ 2) (c : F) (h : (t → F) → (t → F) → F) :
    QuotientOrder (unitary (Fin 1) σ c h) 162 ∧
    QuotientOrder (_root_.commutator (unitary (Fin 1) σ c h)) 162 := by
  obtain ⟨d,hd,hz⟩ := skew_scale hs hn c
  let G := unitary (Fin 1) σ c h
  let f := (line hd σ).codRestrict G (line_mem hs hd hz h)
  have hi : Function.Injective f :=
    fun _ _ he => line_inj (t := t) hd σ (congrArg Subtype.val he)
  have hm : 2 * Fintype.card (Index (Fin 1) t)^2 ≤ (6:ℕ)^2 := by
    have h' : Fintype.card (Index (Fin 1) t) ≤ 4 := by
      simp only [Index,Fintype.card_sum,Fintype.card_fin]
      omega
    exact le_trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h' 2)) (by decide)
  have hh : Nat.card G ≤ Nat.card (fixed σ) ^ (6:ℕ)^2 := by
    refine ((Nat.card_le_card_of_injective _ G.subtype_injective).trans
      SimpleDegree.sl_size).trans ((Nat.pow_le_pow_left (fixed_size hs hn) _).trans ?_)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right Nat.card_pos hm
  exact ⟨block_order (by decide) f hi hh (by decide),derived_order (by decide) f hi hh (by decide)⟩

end LogRank.ClassicalDegree
