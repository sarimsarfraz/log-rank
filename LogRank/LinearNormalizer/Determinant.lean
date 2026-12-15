module
public import LogRank.LinearNormalizer.Adjoint

/-! Bounding the determinant-one part of a normal subgroup of class two. -/
@[expose] public section
noncomputable section
namespace LogRank.LinearNormalizer
open Finset
open scoped Classical Pointwise

open GroupEntropy Subgroup Real
open scoped Classical commutatorElement Matrix ComplexConjugate

variable {D δ : Type} [Group D] [Fintype D] [Fintype δ] [DecidableEq δ] [Nonempty δ]
    {U : URep D δ} {r : ℕ} {B : ℝ}


open Sections Interaction.Solvable

def det (U : URep D δ) : D →* ℂˣ :=
  (Matrix.detMonoidHom.comp U.mat).toHomUnits

omit [Fintype D] [Nonempty δ] in
lemma mem_det_ker (U : URep D δ) (x : D) :
    x ∈ (det U).ker ↔ (U.mat x).det = 1 := by
  rw [MonoidHom.mem_ker]
  exact Units.ext_iff

variable {C : Subgroup D}

omit [Fintype D] in
lemma scalar_count (hu : Function.Injective U.mat)
    (hd : C ≤ (det U).ker)
    (hs : ∀ x : C, x ∈ center C → ∃ z : ℂ, U.mat x = z • 1) :
    Nat.card (center C) ≤ Fintype.card δ := by
  choose f hf using fun x : center C => hs x x.property
  let s := Polynomial.nthRootsFinset (Fintype.card δ) (1:ℂ)
  have hm (x) : f x ∈ s := by
    rw [Polynomial.mem_nthRootsFinset Fintype.card_pos]
    have he := (mem_det_ker U _).mp (hd x.val.property)
    rwa [hf,Matrix.det_smul,Matrix.det_one,mul_one] at he
  have hi : Function.Injective (fun x => (⟨f x,hm x⟩ : s)) := by
    intro x y he
    have hh : f x = f y := congrArg Subtype.val he
    exact Subtype.ext (Subtype.ext (hu (by rw [hf,hf,hh])))
  apply (Nat.card_le_card_of_injective _ hi).trans
  rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)

lemma classTwo_log (hp : Primitive U) (hu : Function.Injective U.mat)
    [C.Normal] (hc : ⁅C,C⁆ ≤ centralizer C) (hd : C ≤ (det U).ker) :
    log (Nat.card C:ℝ) ≤ log (Fintype.card δ:ℝ) * (1 + 4 * log (Fintype.card δ:ℝ)) := by
  let _ := abelian_center C
  have hi := class_two_order (U.restrict C)
    (fun _ _ h => Subtype.ext (hu h)) (class_two_of_comm hc)
  refine hi.trans (mul_le_mul_of_nonneg_right (log_nat_mono Nat.card_pos
    (scalar_count hu hd ?_)) (by linarith only [log_natCast_nonneg (Fintype.card δ)]))
  intro x hx
  refine hp.scalar (C ⊓ centralizer C) ⟨x,x.property,mem_centralizer_iff.mpr ?_⟩
  intro y hy
  exact congrArg Subtype.val (mem_center_iff.mp hx (⟨y,hy⟩ : C))

end LogRank.LinearNormalizer
