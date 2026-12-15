module

public import LogRank.GroupEntropy.Averager
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Orthogonality from scalar commutants, before a full table is available. -/
@[expose] public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate Matrix Classical
open Module Finset
namespace LogRank.GroupEntropy

variable {G ι κ : Type} [Group G] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

namespace URep

def Scalar (U : URep G ι) : Prop :=
  ∀ M ∈ U.inter U, ∃ c : ℂ, M = c • (1 : Matrix ι ι ℂ)

variable {U : URep G ι} {V : URep G κ}

theorem Scalar.inter_self [Nonempty ι] (h : U.Scalar) :
    finrank ℂ (U.inter U) = 1 := by
  have he : U.inter U = Submodule.span ℂ {(1 : Matrix ι ι ℂ)} := by
    ext M
    rw [Submodule.mem_span_singleton]
    constructor
    · intro hm
      obtain ⟨c,hc⟩ := h M hm
      exact ⟨c,hc.symm⟩
    · rintro ⟨c,rfl⟩
      exact Submodule.smul_mem _ _ (show (1 : Matrix ι ι ℂ) ∈ U.inter U by
        rw [mem_inter_iff]
        simp)
  rw [he, finrank_span_singleton one_ne_zero]

lemma inter_star {M} (hM : M ∈ U.inter V) : Mᴴ ∈ V.inter U := by
  rw [mem_inter_iff] at *
  intro g
  have h := congrArg Matrix.conjTranspose (hM g⁻¹)
  simpa only [Matrix.conjTranspose_mul, U.inv, V.inv, Matrix.conjTranspose_conjTranspose]
    using h.symm

lemma inter_mul {τ : Type} [Fintype τ] [DecidableEq τ] {W : URep G τ}
    {M N} (hM : M ∈ U.inter V) (hN : N ∈ V.inter W) : M * N ∈ U.inter W := by
  rw [mem_inter_iff] at *
  intro g
  rw [← Matrix.mul_assoc, hM, Matrix.mul_assoc, hN, Matrix.mul_assoc]

theorem Scalar.chi_eq (hU : U.Scalar) (hV : V.Scalar)
    {M} (hm : M ∈ U.inter V) (hn : M ≠ 0) : U.chi = V.chi := by
  have hs := inter_star hm
  obtain ⟨c,hc⟩ := hU _ (inter_mul hm hs)
  obtain ⟨d,hd⟩ := hV _ (inter_mul hs hm)
  have he : c = d := by
    apply smul_left_injective ℂ hn
    have h := Matrix.mul_assoc M Mᴴ M
    rwa [hc, hd, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one] at h
  subst c
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hd
    open scoped ComplexOrder in exact hn (Matrix.conjTranspose_mul_self_eq_zero.mp hd)
  funext g
  apply mul_left_cancel₀ hd0
  have hg := (U.mem_inter_iff V M).mp hm g
  have h := Matrix.trace_mul_comm (U.mat g * M) Mᴴ
  rw [Matrix.mul_assoc, hc, Matrix.mul_smul, Matrix.mul_one,
    hg, ← Matrix.mul_assoc, hd, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul] at h
  exact h

end URep

def SimpleChar (χ : G → ℂ) : Prop :=
  ∃ d : ℕ, 1 ≤ d ∧ ∃ U : URep G (Fin d), U.Scalar ∧ χ = U.chi

theorem SimpleChar.orth [Fintype G] {χ ψ : G → ℂ} (hχ : SimpleChar χ) (hψ : SimpleChar ψ) :
    (∑ g, χ g * conj (ψ g)) = if χ = ψ then (Fintype.card G : ℂ) else 0 := by
  by_cases h : χ = ψ
  · subst ψ
    obtain ⟨d,hd,U,hU,rfl⟩ := hχ
    have : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
    rw [U.char_inner, hU.inter_self, ite_eq_left rfl, Nat.cast_one, mul_one]
  · rw [ite_eq_right h]
    obtain ⟨d,_,U,hU,rfl⟩ := hχ
    obtain ⟨e,_,V,hV,rfl⟩ := hψ
    have he : U.inter V = ⊥ :=
      (Submodule.eq_bot_iff _).mpr (fun _ hm => by
        by_contra hn
        exact h (hU.chi_eq hV hm hn))
    rw [U.char_inner, Submodule.finrank_eq_zero.mpr he, Nat.cast_zero, mul_zero]

end LogRank.GroupEntropy
