module

public import LogRank.AltSlots.Copies

/-!
# Trivial first projective action and the centralizer
-/

@[expose] public section
noncomputable section
namespace LogRank.AltSlots
open GroupEntropy Interaction.Clifford Finset Module
open scoped Classical Matrix InnerProductSpace ComplexConjugate

variable {G A ι : Type} [Group G] [Fintype G] [Fintype A] [Fintype ι] [DecidableEq ι]
  {N : Subgroup G} (P : Table N A) (U : URep G ι) (a : A)

variable {P U a} {S : Subgroup G} [N.Normal]

/-- If the conjugating operators in the first projective factor are scalar,
conjugation is invisible to the irreducible N-type. -/
theorem fixed_of_scalar
    (T : S → Matrix (Fin (P.dim a)) (Fin (P.dim a)) ℂ)
    (hi : ∀ s : S, ∀ n : N,
      T s * (P.rep a).mat n = (P.rep a).mat (conjH N (s:G) n) * T s)
    (hs : ∀ s, ∃ z : ℂ, z ≠ 0 ∧ T s = z • 1) : Fixed P a S := by
  intro s n
  obtain ⟨z,hz,he⟩ := hs s
  have ht := hi s n
  rw [he,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,Matrix.mul_one] at ht
  exact smul_right_injective _ hz ht.symm

namespace Fixed

theorem stabilizes (h : Fixed P a S) : S ≤ inertia (action P) a := by
  intro g hg
  rw [mem_inertia,action_apply]
  apply P.chi_injective
  funext n
  rw [chi_act]
  exact congrArg Matrix.trace (h (⟨g,hg⟩:S)⁻¹ n)

theorem preserves (h : Fixed P a S) (U : URep G ι) (s : S) :
    U.mat (s:G) * projection P U a = projection P U a * U.mat (s:G) :=
  (isotypic P U).fixed a s (h.stabilizes s.property)

/-- On the type space, S centralizes the action of N. -/
theorem centralizes (h : Fixed P a S) (U : URep G ι) (s : S) (n : N) :
    U.mat (s:G) * U.mat (n:G) * projection P U a =
      U.mat (n:G) * U.mat (s:G) * projection P U a := by
  have he : U.mat (conjH N (s:G) n : G) * projection P U a =
      U.mat (n:G) * projection P U a := by
    let C := copies P U a
    rw [← C.complete,Matrix.mul_sum,Matrix.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,C.intertwines,C.intertwines,h s n]
  have hm : U.mat (s:G) * U.mat (n:G) = U.mat (conjH N (s:G) n : G) * U.mat (s:G) := by
    rw [← map_mul,← map_mul,conjH_apply,inv_mul_cancel_right]
  rw [hm,Matrix.mul_assoc,Matrix.mul_assoc, h.preserves U s,← Matrix.mul_assoc,he,Matrix.mul_assoc]

lemma mul_inter (h : Fixed P a S) (s : S) {M : Matrix ι (Fin (P.dim a)) ℂ}
    (hm : M ∈ (U.restrict N).inter (P.rep a)) :
    U.mat (s:G) * M ∈ (U.restrict N).inter (P.rep a) := by
  rw [URep.mem_inter_iff]
  intro n
  let y := conjH N (s:G)⁻¹ n
  have he : U.mat (n:G) * U.mat (s:G) = U.mat (s:G) * U.mat (y:G) := by
    unfold y
    rw [← map_mul,← map_mul,conjH_apply,inv_inv,← mul_assoc,mul_inv_cancel_left]
  have hf : (P.rep a).mat y = (P.rep a).mat n := h s⁻¹ n
  rw [URep.restrict_mat,← Matrix.mul_assoc,he,Matrix.mul_assoc]
  change _ * ((U.restrict N).mat y * M) = _
  rw [(URep.mem_inter_iff _ _ _).mp hm,hf,Matrix.mul_assoc]

lemma scalar_intersection (h : Fixed P a S) (s : S) (hs : (s:G) ∈ N) :
    ∃ z : ℂ, (P.rep a).mat ⟨s,hs⟩ = z • 1 := by
  refine P.schur a _ fun n => ?_
  let t : N := ⟨s,hs⟩
  have he : conjH N (s:G) n * t = t * n := by
    apply Subtype.ext
    rw [Subgroup.coe_mul,conjH_apply]
    exact inv_mul_cancel_right _ _
  have ht := congrArg (P.rep a).mat he
  rw [map_mul,map_mul,h s n] at ht
  exact ht

end Fixed

end LogRank.AltSlots
