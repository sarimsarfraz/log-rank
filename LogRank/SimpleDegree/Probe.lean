module
public import LogRank.Interaction.Solvable.Vector
public import LogRank.UnitaryBasis
public import LogRank.Sections.Types

/-! Separating translates of a single abelian eigenvector. -/
@[expose] public section
noncomputable section
namespace LogRank.SimpleDegree
open Finset
open scoped Classical Pointwise

open GroupEntropy Subgroup Real
open scoped Classical Matrix ComplexConjugate

variable {G I ι : Type} [Group G] [Fintype ι] [DecidableEq ι]


open Interaction.Solvable Interaction.Clifford
open scoped InnerProductSpace

/-- A matrix coefficient of an abelian subgroup acts nontrivially
on a simultaneous eigenvector whenever it acts nontrivially at all. -/
lemma detected_eigenvector [Finite G] (U : URep G ι) (H : Subgroup G)
    [IsMulCommutative H] (z : H) (hz : U.mat z ≠ 1) :
    ∃ v : EuclideanSpace ℂ ι, v ≠ 0 ∧ (spaceAction U).ρ z v ≠ v ∧
      ∀ h : H, ∃ c : ℂ, (spaceAction U).ρ h v = c • v := by
  let _ := Fintype.ofFinite G
  obtain ⟨n,⟨P⟩⟩ := table_exists H
  have h : ∃ a ∈ occurs P (U.restrict H), (P.rep a).mat z ≠ 1 := by
    by_contra! hn
    apply hz
    change (U.restrict H).mat z = 1
    rw [← URep.chi_id_iff,P.decompose,Table.combine]
    refine sum_congr rfl fun a _ => ?_
    by_cases ha : 0 < P.multiplicity (U.restrict H) a
    · rw [Table.chi,((P.rep a).chi_id_iff z).mpr
        (hn a ((mem_occurs _ _ _).mpr ha))]
    simp [Nat.eq_zero_of_not_pos ha]
  obtain ⟨a,ha,hz'⟩ := h
  obtain ⟨M,hM,hne⟩ := inter_exists P (U.restrict H) ha
  obtain ⟨j,hj⟩ : ∃ j, M.col j ≠ 0 := by
    by_contra! hn
    exact hne (Matrix.ext fun i j => congrFun (hn j) i)
  have hs (h : H) : ∃ c : ℂ, (P.rep a).mat h = c • 1 :=
    P.schur a _ (fun k => by rw [← map_mul,← map_mul,mul_comm' k h])
  choose c hc using hs
  let v : EuclideanSpace ℂ ι := WithLp.toLp 2 (M.col j)
  have hv : v ≠ 0 := fun he => hj (congrArg WithLp.ofLp he)
  have he (h : H) : (spaceAction U).ρ h v = c h • v := by
    apply WithLp.ofLp_injective 2
    change (U.restrict H).mat h *ᵥ M.col j = c h • M.col j
    rw [← Matrix.mulVec_single_one, Matrix.mulVec_mulVec,
      (URep.mem_inter_iff _ _ _).mp hM h,hc,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mulVec]
  refine ⟨v,hv,?_,fun h => ⟨c h,he h⟩⟩
  rw [he]
  intro hze
  apply hz'
  have hh : c z = 1 := smul_left_injective ℂ hv (hze.trans (one_smul ℂ v).symm)
  rw [hc,hh,one_smul]

/-- Every two translates give distinct eigenvalues on some common
operator. The translating elements need not normalize the subgroup. -/
theorem probe_bound [Finite G] [Finite I] (U : URep G ι)
    (H : Subgroup G) [IsMulCommutative H] (z : G) (hz : z ∈ H) (hne : U.mat z ≠ 1)
    (g : I → G) (ht : ∀ i j, i ≠ j → ∃ t : G, ∃ h ∈ H,
      t * g i = g i * h ∧ t * g j = g j * (h * z)) :
    Nat.card I ≤ Fintype.card ι := by
  obtain ⟨v,hv,hz',hs⟩ := detected_eigenvector U H ⟨z,hz⟩ hne
  let A := spaceAction U
  let f (i : I) := A.ρ (g i) v
  have hi : LinearIndependent ℂ f := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero (fun _ => apply_ne A _ hv) ?_
    intro i j hij
    by_contra hh
    obtain ⟨t,h,hh',h₁,h₂⟩ := ht i j hij
    obtain ⟨a,ha⟩ := hs ⟨h,hh'⟩
    obtain ⟨b,hb⟩ := hs ⟨h*z,H.mul_mem hh' hz⟩
    change A.ρ h v = a • v at ha
    change A.ρ (h*z) v = b • v at hb
    have hi : A.ρ t (f i) = a • f i := by
      unfold f
      rw [← apply_mul,h₁,apply_mul,ha,map_smul]
    have hj : A.ρ t (f j) = b • f j := by
      unfold f
      rw [← apply_mul,h₂,apply_mul,hb,map_smul]
    have he := eigen_equal A hi hj hh
    have ht' : A.ρ h (A.ρ z v) = A.ρ h v := by rw [← apply_mul,hb,ha,he]
    have hw := congrArg (A.ρ h⁻¹) ht'
    simp only [← apply_mul A h⁻¹ h,inv_mul_cancel,apply_one] at hw
    exact hz' hw
  let _ := Fintype.ofFinite I
  rw [Nat.card_eq_fintype_card,← finrank_euclideanSpace (𝕜 := ℂ) (ι := ι)]
  exact hi.fintype_card_le_finrank

end LogRank.SimpleDegree
