module

public import LogRank.GroupEntropy.Averager
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Character decomposition from the degree count

The sum of the degree-weighted characters has all its energy at
the identity. This gives a pointwise inversion formula. For a central
function each matrix block is scalar by the intertwiner argument, so
the coefficients of a character are natural multiplicities.
-/

@[expose] public section
noncomputable section

namespace LogRank.GroupEntropy

open Finset
open scoped Matrix Kronecker ComplexConjugate Classical

namespace URep

variable {G ι κ : Type} [Group G] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] (U : URep G ι) (V : URep G κ)

def tensor : URep G (ι × κ) where
  mat := {
    toFun := fun g => U.mat g ⊗ₖ V.mat g
    map_one' := by simp
    map_mul' := fun _ _ => by simp only [map_mul,Matrix.mul_kronecker_mul] }
  inv g := by
    change U.mat g⁻¹ ⊗ₖ V.mat g⁻¹ = (U.mat g ⊗ₖ V.mat g)ᴴ
    rw [U.inv,V.inv,Matrix.conjTranspose_kronecker]

@[simp] theorem chi_tensor (g : G) : (U.tensor V).chi g = U.chi g * V.chi g :=
  Matrix.trace_kronecker _ _

def trivial (G : Type) [Group G] : URep G (Fin 1) where
  mat := 1
  inv _ := by simp

@[simp] theorem chi_trivial (g : G) : (trivial G).chi g = 1 := by
  simp [chi,trivial]

end URep

namespace Table

variable {G A : Type} [Group G] [Fintype G] [Fintype A] (P : Table G A)

def combine (f : A → ℂ) (g : G) : ℂ := ∑ a, f a * P.chi a g

theorem combine_inner (f : A → ℂ) (b : A) :
    ∑ g, P.combine f g * conj (P.chi b g) = f b * Fintype.card G := by
  simp only [combine,sum_mul,mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum,chi,orth]
  simp

theorem combine_injective : Function.Injective P.combine := by
  intro f h he
  funext a
  have hn : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply mul_right_cancel₀ hn
  rw [← P.combine_inner,← P.combine_inner,he]

theorem combine_pair (f h : A → ℂ) :
    ∑ g, P.combine f g * conj (P.combine h g) =
    Fintype.card G * ∑ a, f a * conj (h a) := by
  calc
    _ = ∑ g, ∑ a, (P.combine f g * conj (P.chi a g)) * conj (h a) := by
      refine sum_congr rfl fun g _ => ?_
      change P.combine f g * conj (∑ a, h a * P.chi a g) = _
      rw [map_sum,mul_sum]
      exact sum_congr rfl fun a _ => by rw [map_mul]; ring
    _ = _ := by
      rw [sum_comm]
      simp only [← sum_mul,combine_inner]
      rw [mul_sum]
      exact sum_congr rfl fun a _ => by ring

theorem combine_delta (a : A) :
    P.combine (fun b => if b = a then 1 else 0) = P.chi a := by
  funext g
  simp [combine]

theorem chi_injective : Function.Injective P.chi := by
  intro a b h
  rw [← P.combine_delta,← P.combine_delta] at h
  have he := congrFun (P.combine_injective h) a
  by_contra hn
  simp [hn] at he

def regular : G → ℂ := P.combine (fun a => P.dim a)

theorem regular_one : P.regular 1 = Fintype.card G := by
  simp only [regular,combine,chi_one,← sq]
  exact_mod_cast P.complete

theorem regular_eq (g : G) : P.regular g = if g = 1 then (Fintype.card G : ℂ) else 0 := by
  by_cases hg : g = 1
  · rw [hg,ite_eq_left rfl,regular_one]
  rw [ite_eq_right hg]
  have hE : ∑ h, P.regular h * conj (P.regular h) = (Fintype.card G : ℂ)^2 := by
    rw [regular,combine_pair]
    simp only [map_natCast,← sq]
    rw [show ∑ a, (P.dim a : ℂ)^2 = (Fintype.card G : ℂ) by exact_mod_cast P.complete,sq]
  have h₀ : ∑ h ∈ univ.erase 1, Complex.normSq (P.regular h) = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,Complex.ofReal_zero]
    simp only [← Complex.mul_conj]
    rw [sum_erase_eq_sub (mem_univ 1),hE,P.regular_one,map_natCast,sq,sub_self]
  exact Complex.normSq_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
    (fun h _ => Complex.normSq_nonneg (P.regular h))).mp h₀ g (mem_erase.mpr ⟨hg,mem_univ _⟩))

/-- Central Fourier matrix, without normalization by the group order. -/
def block (f : G → ℂ) (a : A) : Matrix (Fin (P.dim a)) (Fin (P.dim a)) ℂ :=
  ∑ h, f h • (P.rep a).mat h⁻¹

theorem block_scalar (f : G → ℂ) (hf : ∀ g h, f (g*h*g⁻¹) = f h) (a : A) :
    P.block f a = ((∑ h, f h * conj (P.chi a h)) / (P.dim a : ℂ)) • (1 : Matrix _ _ ℂ) := by
  have he (g : G) : (P.rep a).mat g * P.block f a = P.block f a * (P.rep a).mat g := by
    simp only [block,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,← map_mul]
    refine Fintype.sum_equiv (MulAut.conj g).toEquiv _ _ fun h => ?_
    change f h • _ = f (g*h*g⁻¹) • (P.rep a).mat ((g*h*g⁻¹)⁻¹*g)
    rw [hf,mul_inv_rev,mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_right]
  obtain ⟨c,hc⟩ := P.schur a _ he
  have ht : (P.block f a).trace = ∑ h, f h * conj (P.chi a h) := by
    simp only [block,Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,chi,← URep.chi_inv]
    rfl
  rw [hc,Matrix.trace_smul,Matrix.trace_one,Fintype.card_fin,smul_eq_mul] at ht
  rw [hc,← ht,mul_div_cancel_right₀ _ (P.dim_ne a)]

theorem inversion (f : G → ℂ) (g : G) :
    ∑ a, (P.dim a : ℂ) * ((P.rep a).mat g * P.block f a).trace =
      f g * Fintype.card G := by
  calc
    _ = ∑ a, ∑ h, f h * (P.dim a * P.chi a (g*h⁻¹)) := by
      refine sum_congr rfl fun a _ => ?_
      simp only [block,Matrix.mul_smul,Matrix.trace_sum,
        Matrix.trace_smul,smul_eq_mul,mul_sum,chi,URep.chi,map_mul]
      exact sum_congr rfl fun h _ => by ring
    _ = ∑ h, f h * P.regular (g*h⁻¹) := by rw [sum_comm]; simp [regular,combine,mul_sum]
    _ = _ := by simp [regular_eq,mul_inv_eq_one]

theorem central_inversion (f : G → ℂ) (hf : ∀ g h, f (g*h*g⁻¹) = f h) (g : G) :
    ∑ a, (∑ h, f h * conj (P.chi a h)) * P.chi a g =
      f g * Fintype.card G := by
  rw [← P.inversion f]
  refine sum_congr rfl fun a _ => ?_
  rw [P.block_scalar f hf a,Matrix.mul_smul,Matrix.mul_one,Matrix.trace_smul,smul_eq_mul]
  rw [← mul_assoc,mul_div_cancel₀ _ (P.dim_ne a)]
  rfl

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def multiplicity (U : URep G ι) (a : A) : ℕ := Module.finrank ℂ (U.inter (P.rep a))

theorem decompose (U : URep G ι) : U.chi = P.combine (fun a => P.multiplicity U a) := by
  funext g
  have h := P.central_inversion U.chi U.chi_conj g
  simp only [chi,URep.char_inner] at h
  have hn : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply mul_right_cancel₀ hn
  rw [← h,combine,sum_mul]
  exact sum_congr rfl fun a _ => by simp only [multiplicity,chi]; ring

def mult (a b : A) : A → ℕ := P.multiplicity ((P.rep a).tensor (P.rep b))

theorem tensor (a b : A) (g : G) :
    P.chi a g * P.chi b g = ∑ z, (P.mult a b z : ℂ) * P.chi z g :=
  (URep.chi_tensor _ _ _).symm.trans (congrFun (P.decompose ((P.rep a).tensor (P.rep b))) g)

theorem tensor_dim (a b : A) :
    ∑ z, P.mult a b z * P.dim z = P.dim a * P.dim b := by
  have h := P.tensor a b 1
  simp only [P.chi_one] at h
  exact_mod_cast h.symm

theorem energy (U : URep G ι) :
    ∑ g, U.chi g * conj (U.chi g) =
      (Fintype.card G : ℂ) * (∑ a, (P.multiplicity U a : ℂ)^2) := by
  rw [P.decompose U,P.combine_pair]
  simp [sq]

/-- A character of unit squared norm has a unique constituent. -/
theorem constituent (U : URep G ι)
    (he : ∑ g, U.chi g * conj (U.chi g) = (Fintype.card G : ℂ))
    {z : A} (hz : 0 < P.multiplicity U z) : U.chi = P.chi z := by
  have hn : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [P.energy] at he
  have hsum : ∑ a, (P.multiplicity U a)^2 = 1 := by
    exact_mod_cast (mul_left_cancel₀ hn (he.trans (mul_one _).symm))
  have hs := sum_erase_add (s := univ) (fun a => (P.multiplicity U a)^2) (mem_univ z)
  rw [hsum] at hs
  have hz' : P.multiplicity U z = 1 := by
    have hl : P.multiplicity U z ≤ P.multiplicity U z ^ 2 := by
      rw [sq]
      exact Nat.le_mul_of_pos_right _ hz
    omega
  rw [hz',one_pow] at hs
  have h₀ : ∑ x ∈ univ.erase z, (P.multiplicity U x)^2 = 0 := by omega
  rw [P.decompose U,← P.combine_delta z]
  congr 1
  funext a
  by_cases ha : a = z
  · simp [ha,hz']
  have hh := (sum_eq_zero_iff_of_nonneg (fun x _ => Nat.zero_le ((P.multiplicity U x)^2))).mp
    h₀ a (mem_erase.mpr ⟨ha,mem_univ _⟩)
  have : P.multiplicity U a = 0 := by simpa using hh
  simp [this,ha]

theorem exists_triv : ∃ a, ∀ g, P.chi a g = 1 := by
  let U := URep.trivial G
  have h : ∃ a, 0 < P.multiplicity U a := by
    by_contra! hn
    have h₀ (a : A) : P.multiplicity U a = 0 := Nat.eq_zero_of_le_zero (hn a)
    have hh := congrFun (P.decompose U) 1
    simp only [combine,h₀,Nat.cast_zero,zero_mul,sum_const_zero] at hh
    simp [U] at hh
  obtain ⟨a,ha⟩ := h
  have he : ∑ g, U.chi g * conj (U.chi g) = (Fintype.card G : ℂ) := by simp [U]
  refine ⟨a,fun g => ?_⟩
  rw [← P.constituent U he ha]
  exact URep.chi_trivial _

def triv : A := P.exists_triv.choose

@[simp] theorem chi_triv (g : G) : P.chi P.triv g = 1 := P.exists_triv.choose_spec g

@[simp] theorem dim_triv : P.dim P.triv = 1 := by
  have h := P.chi_triv 1
  rw [P.chi_one] at h
  exact_mod_cast h

end Table
end LogRank.GroupEntropy
