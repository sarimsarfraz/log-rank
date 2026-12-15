module
public import LogRank.BinaryPencil.Matrix
public import LogRank.BinaryPencil.Polynomial

/-! Sharpness of the factor two for maximum-rank binary pencils. -/
@[expose] public section
noncomputable section
namespace LogRank.BinaryPencil
open Finset
open scoped Classical Pointwise


open Matrix Module Submodule

variable {I J : Type} [Fintype I]

/-- A family of diagonal operators covering each coordinate has no rank defect. -/
theorem diagonal_dimension [DecidableEq I] (D : J → I → F) (hd : ∀ i, ∃ j, D j i ≠ 0)
    (W Z : Submodule F (I → F)) (h : ∀ j, ∀ x ∈ W, diagonal (D j) *ᵥ x ∈ Z) :
    finrank F W ≤ finrank F Z := by
  by_cases hw : W = ⊥
  · rw [hw,finrank_bot]; omega
  obtain ⟨x,hx,hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hw
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by by_contra! hh; exact hx' (funext hh)
  obtain ⟨j,hj⟩ := hd i
  let p : (I → F) →ₗ[F] F := LinearMap.proj i
  have hu : W ⊓ p.ker < W := lt_of_le_not_ge inf_le_left fun ha => hi (ha hx).2
  have hv : Z ⊓ p.ker < Z := by
    apply lt_of_le_not_ge inf_le_left
    intro ha
    have he : (diagonal (D j) *ᵥ x) i = 0 := (ha (h j x hx)).2
    rw [mulVec_diagonal] at he
    exact mul_ne_zero hj hi he
  have hu' := finrank_lt_finrank_of_lt hu
  have hv' := finrank_lt_finrank_of_lt hv
  have hk : ∀ j, ∀ x ∈ W ⊓ p.ker, diagonal (D j) *ᵥ x ∈ Z ⊓ p.ker := by
    intro k y hy
    have hzero : y i = 0 := hy.2
    exact ⟨h k y hy.1,show (diagonal (D k) *ᵥ y) i = 0 by rw [mulVec_diagonal,hzero,mul_zero]⟩
  have hh := diagonal_dimension D hd _ _ hk
  have he := map_kernel W p
  have ha := (W.map p).finrank_le
  rw [finrank_self] at ha
  omega
termination_by finrank F W

/-- Coordinate i evaluates the i-th bit of a nonzero test vector. -/
abbrev Tests (I : Type) := {w : I → F // w ≠ 0}

def diagFamily [DecidableEq I] (i : I) := diagonal fun w : Tests I => w.val i

theorem diag_rank [DecidableEq I] (z : I → F) :
    2 * (pencil diagFamily z).rank ≤ 2^Fintype.card I := by
  have he : pencil diagFamily z = diagonal (fun w : Tests I => z ⬝ᵥ w.val) := by
    ext i j
    by_cases h : i = j
    · simp [pencil,h,diagFamily,dotProduct,Matrix.sum_apply,Matrix.smul_apply]
    simp [pencil,h,diagFamily,Matrix.sum_apply,Matrix.smul_apply]
  rw [he,Matrix.rank_diagonal]
  let T := {w : Tests I // z ⬝ᵥ w.val ≠ 0}
  change 2 * Fintype.card T ≤ _
  by_cases h : Nonempty T
  · let t := h.some.val.val
    have ht : z ⬝ᵥ t = 1 := (bit_cases _).resolve_left h.some.property
    let f := fun x : F × T => x.2.val.val + x.1 • t
    have hf : Function.Injective f := by
      intro x y hxy
      have hi (x : F × T) : z ⬝ᵥ f x = 1 + x.1 := by
        rw [show f x = _ + _ from rfl, dotProduct_add, dotProduct_smul,
          (bit_cases _).resolve_left x.2.property,ht,smul_eq_mul,mul_one]
      have h₁ : x.1 = y.1 := add_left_cancel ((hi x).symm.trans
        ((congrArg (fun t => z ⬝ᵥ t) hxy).trans (hi y)))
      dsimp only [f] at hxy
      rw [h₁] at hxy
      exact Prod.ext h₁ (Subtype.ext (Subtype.ext (add_right_cancel hxy)))
    simpa only [Fintype.card_prod,Fintype.card_fun,ZMod.card] using
      Fintype.card_le_of_injective f hf
  have : IsEmpty T := not_nonempty_iff.mp h
  rw [Fintype.card_eq_zero_iff.mpr this,mul_zero]
  exact Nat.zero_le _

lemma num_nonzero {U : Type} [Fintype U] [Zero U] [DecidableEq U] :
    Fintype.card {x : U // x ≠ 0} = Fintype.card U - 1 := by
  simp

lemma card_inequality {U : Type} [Fintype U] (W Z : Submodule F (U → F))
    (h : finrank F W ≤ finrank F Z) :
    Fintype.card U ≤ finrank F ((U → F) ⧸ W) + finrank F Z := by
  have he := W.finrank_quotient_add_finrank
  rw [finrank_pi] at he
  omega

lemma tests_card [DecidableEq I] : Fintype.card (Tests I) = 2^Fintype.card I - 1 := by
  unfold Tests
  rw [num_nonzero,Fintype.card_fun,ZMod.card]

lemma nat_upper {a b c d : ℕ} (h : a ≤ b+c) (he : a = d-1) : d ≤ 1+b+c := by omega

theorem diag_cost [DecidableEq I]
    (W Z : Submodule F (Tests I → F))
    (h : ∀ i : I, ∀ x ∈ W, diagFamily i *ᵥ x ∈ Z) :
    2^Fintype.card I ≤ 1 + finrank F ((Tests I → F) ⧸ W) + finrank F Z := by
  have hd (w : Tests I) : ∃ i, w.val i ≠ 0 := by
    by_contra! hh
    exact w.property (funext hh)
  have hh : finrank F W ≤ finrank F Z :=
    diagonal_dimension (I := Tests I) (J := I) (fun i w => w.val i) hd W Z h
  apply nat_upper (card_inequality (U := Tests I) W Z hh)
  exact tests_card (I := I)

/-- For s = 2^k, a pencil of k+1 matrices can require compression cost 2s−1. -/
theorem sharp (k : ℕ) :
    ∃ A : Fin (k+1) → Matrix (Tests (Fin (k+1))) (Tests (Fin (k+1))) F,
      (∀ z, (pencil A z).rank ≤ 2^k) ∧
      ∀ W Z : Submodule F (Tests (Fin (k+1)) → F),
        (∀ i, ∀ x ∈ W, A i *ᵥ x ∈ Z) →
        2*(2^k) ≤ 1 + finrank F ((Tests (Fin (k+1)) → F) ⧸ W) + finrank F Z := by
  refine ⟨diagFamily,fun z => ?_,fun W Z h => ?_⟩
  · have he := diag_rank z
    rw [Fintype.card_fin,pow_succ] at he
    omega
  have hh := diag_cost W Z h
  rw [Fintype.card_fin,pow_succ] at hh
  omega

end LogRank.BinaryPencil
