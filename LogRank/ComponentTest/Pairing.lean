module

public import LogRank.ComponentTest.Orthogonal

/-!
# Diagonal pairing from the kernel transfer property
-/

@[expose] public section
noncomputable section
namespace LogRank.ComponentTest
open GroupEntropy Interaction.Tensor Interaction.Clifford Finset Subgroup
open scoped Classical Matrix ComplexConjugate commutatorElement

variable {G Q ι κ A : Type} [Group G] [Group Q]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {φ : G →* Q} {K : Subgroup G} {L : Subgroup Q} {U : URep G ι} {V : URep G κ}

variable {H : Subgroup G} [Fintype G]
    (h : (U.restrict K).inter (V.restrict K) ≤ (U.restrict H).inter (V.restrict H))

def corr (U : URep G ι) (V : URep G κ) (K : Subgroup G) (g : G) :=
  ∑ k : K, U.chi (g*k) * conj (V.chi (g*k))

include h in
lemma corr_const (g : G) (x : H) :
    corr U V K (g*x) = corr U V K g := by
  have hn : (Fintype.card K:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hm : ∑ k : K, U.act V (g*x*k) = ∑ k : K, U.act V (g*k) := by
    apply LinearMap.ext
    intro M
    have hh := h ((U.restrict K).averager_mem (V.restrict K) M)
    have he : U.act V x ((U.restrict K).averager (V.restrict K) M) =
        (U.restrict K).averager (V.restrict K) M :=
      (URep.act_fixed _ _ _).mp hh x
    simp only [URep.averager,LinearMap.smul_apply,LinearMap.sum_apply,map_smul,map_sum] at he
    have he' : (∑ k : K, U.act V x (U.act V k M)) = ∑ k : K, U.act V k M :=
      smul_right_injective _ (inv_ne_zero hn) he
    simp only [LinearMap.sum_apply,URep.act_mul,← map_sum,he']
  have htr := congrArg (LinearMap.trace ℂ _) hm
  simp only [map_sum,URep.trace_act] at htr
  exact htr

include h in
lemma pairing_vanish {f t : G → ℂ}
    (hf : ∀ g, ∀ k : K, f (g*k) = f g) (ht : ∀ g, ∀ k : K, t (g*k) = t g)
    (hz : ∀ g, ∑ x : H, f (g*x) * conj (t (g*x)) = 0) : pairing U V f t = 0 := by
  have hs : (Fintype.card K:ℂ) * pairing U V f t =
      ∑ g, corr U V K g * (f g * conj (t g)) := by
    rw [pairing,← sum_cosets K]
    refine sum_congr rfl fun g _ => ?_
    rw [corr,sum_mul]
    exact sum_congr rfl fun k _ => by rw [hf,ht,map_mul,mul_mul_mul_comm]
  have he : (Fintype.card H:ℂ) * (Fintype.card K:ℂ) * pairing U V f t = 0 := by
    rw [mul_assoc,hs,← sum_cosets H]
    refine sum_eq_zero fun g _ => ?_
    simp only [corr_const h,← mul_sum,hz,mul_zero]
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))

variable [H.Normal] [Fintype A]
    (P : Table H A) {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {a : URep G α} {b : URep G β}

lemma partial_const (ha : K ≤ a.ker) (y : A) (g : G) (k : K) :
    (isotypic P a).partialChar y (g*k) = (isotypic P a).partialChar y g := by
  rw [System.partialChar,System.partialChar,map_mul,(a.mem_ker _).mp (ha k.property),Matrix.mul_one]

include h in
theorem off_diagonal (ha : K ≤ a.ker) (hb : K ≤ b.ker) :
    ∀ y z, y ≠ z → sectionPair U V (isotypic P a) (isotypic P b) y z = 0 := by
  intro y z hyz
  exact pairing_vanish h (partial_const P ha y) (partial_const P hb z) (translate_orth P a b hyz)

end LogRank.ComponentTest
