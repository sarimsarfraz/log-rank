module

public import LogRank.ActualSymplectic.Generate
public import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Noncentral kernels move some vector off its perpendicular space
-/

@[expose] public section
noncomputable section
namespace LogRank.ActualSymplectic
open Matrix Subgroup Finset
open scoped Classical Matrix commutatorElement

variable {n F : Type} [Fintype n] [DecidableEq n] [Field F]

/-- The squares of all pairings determine a nonzero vector up to a scalar
of square one. This argument does not divide by two. -/
lemma proportional {x y : Vec n F} (hx : x ≠ 0)
    (h : ∀ z, B x z ^ 2 = B y z ^ 2) : ∃ c : F, c^2 = 1 ∧ y = c • x := by
  obtain ⟨u,hu⟩ := pair_ne hx
  refine ⟨B y u / B x u,?_,B_ext fun z => ?_⟩
  · rw [div_pow,← h,div_self (pow_ne_zero _ hu)]
  · let w := (B x u) • z - (B x z) • u
    have hw : B x w = 0 := by simp only [w,B_sub',B_smul']; ring
    have hv : B y w = 0 := by
      have hs := h w
      rw [hw,zero_pow (by decide : 2 ≠ 0)] at hs
      exact eq_zero_of_pow_eq_zero hs.symm
    rw [B_smul]
    simp only [w,B_sub',B_smul'] at hv
    rw [div_mul_eq_mul_div,eq_div_iff hu,mul_comm,mul_comm (B y u),sub_eq_zero.mp hv]

variable {Q : Type} [Group Q] (p : symplecticGroup n F →* Q)

lemma commute_all [Finite F] (q : Q) (ht : ∀ x a, Commute q (p (T x a)))
    (g : symplecticGroup n F) : Commute q (p g) := by
  let H := (centralizer {q}).comap p
  have he : H = ⊤ := by
    apply generate
    intro x a
    apply mem_centralizer_iff.mpr
    intro t ht'
    rw [Set.mem_singleton_iff.mp ht']
    exact ht x a
  have hg : p g ∈ centralizer {q} := (show g ∈ H from he.symm ▸ mem_top _)
  exact mem_centralizer_iff.mp hg q rfl

lemma image_move {g : symplecticGroup n F} (hg : p g = 1) (x : Vec n F) (a : F) :
    p (T (act g x) a) = p (T x a) := by
  rw [← T_conj,map_mul,map_mul,map_inv,hg,inv_one,mul_one,one_mul]

/-- A normal kernel with only orthogonal displacements is central.
Compare the displacements of elementary transformations and their conjugates. -/
theorem kernel_central [Finite F]
    (h : ∀ g : symplecticGroup n F, p g = 1 → ∀ x, B (act g x) x = 0) :
    p.ker ≤ center (symplecticGroup n F) := by
  intro g hg
  have hc (x : Vec n F) (a : F) : Commute g (T x a) := by
    rw [Commute,SemiconjBy,T_move]
    by_cases hx : x = 0
    · rw [hx,act_zero]
    have hs (z : Vec n F) : B x z ^ 2 = B (act g x) z ^ 2 := by
      have ht := h (T (act g x) 1 * (T x 1)⁻¹) (by
        rw [map_mul,map_inv,image_move p (MonoidHom.mem_ker.mp hg),mul_inv_cancel]) z
      have hv : B x (act g x) = 0 := by rw [B_swap,h g hg,neg_zero]
      rw [T_inv,act_mul,act_T,act_T,B_add,B_smul,B_add,B_smul,B_add,B_smul,
        hv,B_self,B_swap z x,B_swap z (act g x)] at ht
      apply sub_eq_zero.mp
      refine Eq.trans ?_ ht
      ring
    obtain ⟨c,hc,he⟩ := proportional hx hs
    rw [he,T_rescale,hc,one_mul]
  exact mem_center_iff.mpr fun a =>
    (commute_all (MonoidHom.id _) g hc a).symm

end LogRank.ActualSymplectic
