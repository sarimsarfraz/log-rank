module

public import LogRank.GroupEntropy.Independent

/-!
# Equivalence of full-image restrictions

For two labels retaining full image on H, equality of restricted
characters is equivalent to an invertible matrix intertwining the
restricted actions. In particular a set selected using equivalence of
representations can be used directly in the entropy argument.
-/

@[expose] public section
noncomputable section

namespace LogRank.GroupEntropy

open Finset
open scoped Matrix ComplexConjugate ComplexOrder Classical

namespace URep

variable {G ι κ : Type} [Group G] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] (U : URep G ι) (V : URep G κ)

def restrict (H : Subgroup G) : URep H ι where
  mat := U.mat.comp H.subtype
  inv g := U.inv g

@[simp] theorem restrict_mat (H : Subgroup G) (g : H) : (U.restrict H).mat g = U.mat g := rfl

@[simp] theorem restrict_chi (H : Subgroup G) (g : H) : (U.restrict H).chi g = U.chi g := rfl

/-- An invertible intertwiner between the two representations. -/
def Equivalent : Prop :=
  ∃ (M : Matrix ι κ ℂ) (N : Matrix κ ι ℂ), M * N = 1 ∧ N * M = 1 ∧ M ∈ U.inter V

variable {U V}

theorem Equivalent.chi_eq (h : U.Equivalent V) (g : G) : U.chi g = V.chi g := by
  obtain ⟨M,N,h₁,h₂,hM⟩ := h
  have he := (U.mem_inter_iff V M).mp hM g
  unfold chi
  calc
    _ = (U.mat g * M * N).trace := by rw [Matrix.mul_assoc,h₁,Matrix.mul_one]
    _ = _ := by rw [he,Matrix.trace_mul_cycle,h₂,Matrix.one_mul]

theorem inter_adjoint {M : Matrix ι κ ℂ} (hM : M ∈ U.inter V) : Mᴴ ∈ V.inter U := by
  intro g
  have h := congrArg Matrix.conjTranspose ((U.mem_inter_iff V M).mp hM g⁻¹)
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,U.inv,V.inv,
      Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_conjTranspose] at h
  exact h.symm

theorem inter_mul_adjoint {M : Matrix ι κ ℂ} (hM : M ∈ U.inter V) : M * Mᴴ ∈ U.inter U := by
  intro g
  rw [← Matrix.mul_assoc,(U.mem_inter_iff V M).mp hM,Matrix.mul_assoc,
    (V.mem_inter_iff U Mᴴ).mp (inter_adjoint hM),Matrix.mul_assoc]

theorem equivalent_of_inter {M : Matrix ι κ ℂ} (hM : M ∈ U.inter V) (hM' : M ≠ 0)
    (hu : ∀ L ∈ U.inter U, ∃ c : ℂ, L = c • (1 : Matrix _ _ ℂ))
    (hv : ∀ L ∈ V.inter V, ∃ c : ℂ, L = c • (1 : Matrix _ _ ℂ)) :
    U.Equivalent V := by
  obtain ⟨c,hc⟩ := hu _ (inter_mul_adjoint hM)
  obtain ⟨d,hd⟩ := hv _ (inter_mul_adjoint (inter_adjoint hM))
  rw [Matrix.conjTranspose_conjTranspose] at hd
  have he : c = d := by
    have h : (c-d) • M = 0 := by
      rw [sub_smul,sub_eq_zero]
      calc
        _ = (M * Mᴴ) * M := by rw [hc,Matrix.smul_mul,Matrix.one_mul]
        _ = _ := by rw [Matrix.mul_assoc,hd,Matrix.mul_smul,Matrix.mul_one]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right hM')
  subst d
  have hc' : c ≠ 0 := by
    intro hz
    apply hM'
    apply Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp
    rw [hc,hz,zero_smul,Matrix.trace_zero]
  exact ⟨M,c⁻¹ • Mᴴ,by rw [Matrix.mul_smul,hc,smul_smul,inv_mul_cancel₀ hc',one_smul],
    by rw [Matrix.smul_mul,hd,smul_smul,inv_mul_cancel₀ hc',one_smul],hM⟩

end URep

namespace Table

variable {G A : Type} [Group G] [Fintype G] [Fintype A] (P : Table G A)
  {H : Subgroup G} {a b : A}

theorem full_schur (ha : (P.rep a).Full H) :
    ∀ M ∈ ((P.rep a).restrict H).inter ((P.rep a).restrict H),
      ∃ c : ℂ, M = c • (1 : Matrix _ _ ℂ) := by
  intro M hM
  apply P.schur
  intro g
  obtain ⟨h,hh,he⟩ := ha g
  rw [← he]
  exact (URep.mem_inter_iff _ _ _).mp hM ⟨h,hh⟩

theorem full_equivalent (ha : (P.rep a).Full H) (hb : (P.rep b).Full H) :
    ((P.rep a).restrict H).Equivalent ((P.rep b).restrict H) ↔
      ∀ g ∈ H, P.chi a g = P.chi b g := by
  constructor
  · exact fun h g hg => h.chi_eq ⟨g,hg⟩
  intro he
  let J := ((P.rep a).restrict H).inter ((P.rep b).restrict H)
  have hJ : J ≠ ⊥ := by
    intro h
    have hh := P.full_energy ha
    have he' : ∑ g : H, P.chi a g * conj (P.chi b g) = (Fintype.card H : ℂ) := by
      rw [← hh]
      exact sum_congr rfl fun g _ => by rw [he g g.property]
    have hpair := URep.char_inner ((P.rep a).restrict H) ((P.rep b).restrict H)
    change (∑ g : H, P.chi a g * conj (P.chi b g)) =
      (Fintype.card H : ℂ) * (Module.finrank ℂ J : ℂ) at hpair
    rw [he',h,finrank_bot,Nat.cast_zero,mul_zero] at hpair
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero hpair
  obtain ⟨M,hM,hM'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
  exact URep.equivalent_of_inter hM hM' (P.full_schur ha) (P.full_schur hb)

end Table
end LogRank.GroupEntropy
