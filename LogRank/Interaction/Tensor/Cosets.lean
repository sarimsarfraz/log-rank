module

public import LogRank.Interaction.Tensor.Inner

/-!
# Character orthogonality on each coset

If all H-intertwiners already intertwine G, left translation fixes
the range of the H-average. Taking its trace gives the same character
inner product on every coset.
-/
@[expose] public section
noncomputable section
namespace LogRank.Interaction.Tensor
open GroupEntropy Finset Module
open scoped Matrix Kronecker ComplexConjugate Classical

variable {G ι κ α β : Type} [Group G] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  (U : URep G ι) (V : URep G κ) (a : URep G α) (b : URep G β)

variable [Fintype G] (H : Subgroup G)

lemma coset_map (h : (U.restrict H).inter (V.restrict H) ≤ U.inter V) (g : G) :
    ∑ t : H, U.act V (g*t) = ∑ t : H, (U.restrict H).act (V.restrict H) t := by
  have hn : (Fintype.card H:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply LinearMap.ext
  intro M
  have hm := h ((U.restrict H).averager_mem (V.restrict H) M)
  have hi := (U.act_fixed V _).mp hm g
  simp only [URep.averager,LinearMap.smul_apply,LinearMap.sum_apply,map_smul,map_sum] at hi
  simp only [LinearMap.sum_apply,URep.act_mul]
  exact smul_right_injective _ (inv_ne_zero hn) hi

theorem coset_sum (h : (U.restrict H).inter (V.restrict H) ≤ U.inter V) (g : G) :
    (∑ t : H, U.chi (g*t) * conj (V.chi (g*t))) =
      (Fintype.card H:ℂ) * mult (U.restrict H) (V.restrict H) := by
  have he := congrArg (LinearMap.trace ℂ _) (coset_map U V H h g)
  simp only [map_sum,URep.trace_act] at he
  exact he.trans (URep.char_inner _ _)

theorem sum_cosets (f : G → ℂ) :
    (∑ g, ∑ t : H, f (g*t)) = (Fintype.card H:ℂ) * ∑ g, f g := by
  rw [sum_comm]
  have hh (t : H) : (∑ g, f (g*t)) = ∑ g, f g := Equiv.sum_comp (Equiv.mulRight (t:G)) f
  simp only [hh,sum_const,card_univ,nsmul_eq_mul]

theorem mult_cosets (ha : H ≤ a.ker) (hb : H ≤ b.ker)
    (h : (U.restrict H).inter (V.restrict H) ≤ U.inter V) :
    mult (U.tensor a) (V.tensor b) = mult (U.restrict H) (V.restrict H) * mult a b := by
  have he : ∀ g : G, ∀ t : H, a.chi (g*t) = a.chi g ∧ b.chi (g*t) = b.chi g := by
    intro g t
    simp only [URep.chi,map_mul,(a.mem_ker _).mp (ha t.property),
      (b.mem_ker _).mp (hb t.property),Matrix.mul_one,and_self]
  have hs := sum_cosets H (fun g => (U.tensor a).chi g * conj ((V.tensor b).chi g))
  have hf (g : G) :
      ∑ t : H, (U.tensor a).chi (g*t) * conj ((V.tensor b).chi (g*t)) =
        ((Fintype.card H:ℂ) * mult (U.restrict H) (V.restrict H)) *
          (a.chi g * conj (b.chi g)) := by
    rw [← coset_sum U V H h g,sum_mul]
    exact sum_congr rfl fun t _ => by
      rw [URep.chi_tensor,URep.chi_tensor,(he g t).1,(he g t).2,map_mul,mul_mul_mul_comm]
  simp only [hf,← mul_sum,URep.char_inner] at hs
  have hh : (Fintype.card H:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hg : (Fintype.card G:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply Nat.cast_injective (R := ℂ)
  apply mul_left_cancel₀ hg
  apply mul_left_cancel₀ hh
  rw [Nat.cast_mul]
  refine hs.symm.trans ?_
  unfold mult
  ring

end LogRank.Interaction.Tensor
