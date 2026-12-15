module

public import LogRank.GroupEntropy.Decomposition
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.Group.Subgroup.Finite

/-!
# Full image and character identities

A subgroup retaining the full matrix image samples the same distribution
of character values on every coset. A second character that is trivial
on this subgroup is constant on those cosets.
-/

@[expose] public section
noncomputable section

namespace LogRank.GroupEntropy

open Finset
open scoped Matrix ComplexConjugate ComplexOrder Classical

namespace URep

variable {G ι : Type} [Group G] [Fintype ι] [DecidableEq ι] (U : URep G ι)

def ker : Subgroup G := U.mat.toHomUnits.ker

theorem mem_ker (g : G) : g ∈ U.ker ↔ U.mat g = 1 := by
  rw [ker,MonoidHom.mem_ker]
  exact ⟨fun h => congrArg Units.val h,fun h => Units.ext h⟩

theorem index_ker : U.ker.index = Nat.card (Set.range U.mat) := by
  rw [ker,Subgroup.index_ker]
  let f : U.mat.toHomUnits.range → Set.range U.mat := fun u =>
    ⟨u.val.val,by
      obtain ⟨g,hg⟩ := u.property
      exact ⟨g,congrArg Units.val hg⟩⟩
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_,?_⟩)
  · intro x y h
    exact Subtype.ext (Units.ext (congrArg Subtype.val h))
  rintro ⟨M,g,hg⟩
  exact ⟨⟨_,⟨g,rfl⟩⟩,Subtype.ext hg⟩

theorem chi_id_iff (g : G) : U.chi g = U.chi 1 ↔ U.mat g = 1 := by
  constructor
  · intro h
    have hi : U.chi g⁻¹ = U.chi 1 := by rw [chi_inv,h,chi_one,map_natCast]
    have he : U.mat g * U.mat g⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
    apply sub_eq_zero.mp
    apply Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,← U.inv,Matrix.mul_sub,
      Matrix.sub_mul,he,Matrix.one_mul,Matrix.mul_one,Matrix.trace_sub,
      Matrix.trace_sub,Matrix.trace_sub]
    simp only [chi,map_one] at h hi
    rw [h,hi]
    ring
  intro h
  rw [chi,chi,h,map_one]

theorem chi_eq_mat_iff (g h : G) : U.chi (g⁻¹*h) = U.chi 1 ↔ U.mat g = U.mat h := by
  rw [chi_id_iff,map_mul]
  constructor
  · intro he
    calc
      _ = U.mat g * (U.mat g⁻¹ * U.mat h) := by rw [he,Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc,← map_mul,mul_inv_cancel,map_one,Matrix.one_mul]
  intro he
  rw [← he,← map_mul,inv_mul_cancel,map_one]

/-- The representation has full image on H. -/
def Full (H : Subgroup G) : Prop := ∀ g, ∃ h ∈ H, U.mat h = U.mat g

variable {U} {H D : Subgroup G}

theorem Full.mono (hu : U.Full H) (h : H ≤ D) : U.Full D := by
  intro g
  obtain ⟨x,hx,he⟩ := hu g
  exact ⟨x,h hx,he⟩

theorem Full.coset [Fintype G] (hu : U.Full H) (f : ℂ → ℂ) (g : G) :
    (∑ h : H, f (U.chi (g*h))) = ∑ h : H, f (U.chi h) := by
  obtain ⟨x,hx,he⟩ := hu g
  refine Fintype.sum_equiv (Equiv.mulLeft (⟨x,hx⟩ : H)) _ _ fun h => ?_
  change f (U.chi (g*h)) = f (U.chi (x*h))
  rw [chi,chi,map_mul,map_mul,he]

theorem Full.weighted [Fintype G] (hu : U.Full H) (f : ℂ → ℂ) (w : G → ℂ)
    (hw : ∀ g h, h ∈ H → w (g*h) = w g) :
    (Fintype.card H : ℂ) * (∑ g : G, w g * f (U.chi g)) =
      (∑ g : G, w g) * ∑ h : H, f (U.chi h) := by
  calc
    _ = ∑ _ : H, ∑ g, w g * f (U.chi g) := by simp
    _ = ∑ h : H, ∑ g, w (g*h) * f (U.chi (g*h)) := by
      exact sum_congr rfl fun h _ =>
        (Equiv.sum_comp (Equiv.mulRight (h:G)) (fun g => w g * f (U.chi g))).symm
    _ = _ := by rw [sum_comm]; simp only [hw _ _ (Subtype.property _),← mul_sum,hu.coset,← sum_mul]

theorem Full.calibrate [Fintype G] (hu : U.Full H) (f : ℂ → ℂ)
    (hf : ∑ g, f (U.chi g) = (Fintype.card G : ℂ)) :
    ∑ h : H, f (U.chi h) = (Fintype.card H : ℂ) := by
  have h := hu.weighted f (fun _ => 1) (fun _ _ _ => rfl)
  simp only [one_mul,hf,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  rw [mul_comm] at h
  exact (mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) h).symm

theorem Full.average [Fintype G] (hu : U.Full H) (f : ℂ → ℂ)
    (hf : ∑ g, f (U.chi g) = (Fintype.card G : ℂ)) (w : G → ℂ)
    (hw : ∀ g h, h ∈ H → w (g*h) = w g) :
    (∑ g : G, w g * f (U.chi g)) = ∑ g : G, w g := by
  have h := hu.weighted f w hw
  rw [hu.calibrate f hf,mul_comm (Fintype.card H : ℂ)] at h
  exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) h

end URep
end LogRank.GroupEntropy
