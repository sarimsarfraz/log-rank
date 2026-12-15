module

public import LogRank.GroupEntropy.Independence

/-!
# Pair consequences of the no-fold condition

For a fixed second factor, the first factor can be decoded from the
total key except on a set of weight at most 1/K. This decoder only
uses cancellation on the kernel of the fixed factor.
-/

@[expose] public section
noncomputable section

namespace LogRank.GroupEntropy.Table

open Entropy Entropy.Law Finset Real
open scoped Matrix ComplexConjugate Classical

variable {G A : Type} [Group G] [Fintype G] [Fintype A] (P : Table G A)

theorem key_pair_eq {a b c e : A} (h : P.key a + P.key b = P.key c + P.key e) (g : G) :
    P.chi a g * P.chi b g = P.chi c g * P.chi e g :=
  congrFun (congrArg Additive.toMul h) g

theorem key_cancel_on_ker {a b c : A} (h : P.key a + P.key b = P.key c + P.key b) :
    ∀ g ∈ (P.rep b).ker, P.chi a g = P.chi c g := by
  intro g hg
  have he := P.key_pair_eq h g
  have hb : P.chi b g = P.chi b 1 :=
    ((P.rep b).chi_id_iff g).mpr (((P.rep b).mem_ker g).mp hg)
  rw [hb,P.chi_one] at he
  exact mul_right_cancel₀ (P.dim_ne b) he

theorem full_ker_triv (a : A) (h : (P.rep a).Full (P.rep a).ker) : a = P.triv := by
  have he (g : G) : P.chi a g = P.dim a := by
    obtain ⟨k,hk,hkg⟩ := h g
    rw [← P.chi_one]
    apply ((P.rep a).chi_id_iff _).mpr
    exact hkg.symm.trans (((P.rep a).mem_ker _).mp hk)
  by_contra hn
  have ho := P.orth a P.triv
  rw [ite_eq_right hn] at ho
  change ∑ g, P.chi a g * conj (P.chi P.triv g) = 0 at ho
  simp only [he,chi_triv,map_one,mul_one,sum_const,card_univ,nsmul_eq_mul] at ho
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (P.dim_ne a)) ho

variable {S : Finset A} {K B : ℝ} {μ : A → ℝ} {H : Subgroup G}

theorem nofold_ker (hi : P.SmallImages S B) (hnf : P.NoFold μ S K B)
    (hB : 0 ≤ B) (hK : 1 ≤ K) {b : A} (hb : b ∈ S) :
    ∃ F, P.Representatives (P.rep b).ker S F ∧ (∑ a ∈ S \ F, μ a) ≤ K⁻¹ := by
  have h := hi b hb
  rw [imageSize_eq] at h
  exact hnf _ (h.trans (le_mul_of_one_le_left hB hK))

theorem atom_bound (hi : P.SmallImages S B) (hnf : P.NoFold μ S K B) (hμ : IsLaw μ)
    (hs : ∀ a, μ a ≠ 0 → a ∈ S) (hB : 0 ≤ B) (hK : 1 ≤ K)
    {a : A} (ha : a ≠ P.triv) : μ a ≤ K⁻¹ := by
  by_cases h : μ a = 0
  · rw [h]
    exact inv_nonneg.mpr (zero_le_one.trans hK)
  have hS := hs a h
  obtain ⟨F,⟨_,hg,_⟩,hm⟩ := P.nofold_ker hi hnf hB hK hS
  have hn : a ∉ F := fun hx => ha (P.full_ker_triv a (hg a hx))
  exact (single_le_sum (f := μ) (fun x _ => hμ.1 x) (mem_sdiff.mpr ⟨hS,hn⟩)).trans hm


theorem pair_fail (hi : P.SmallImages S B) (hnf : P.NoFold μ S K B) (hμ : IsLaw μ)
    (hs : ∀ a, μ a ≠ 0 → a ∈ S) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hH : bits H.index + B ≤ K*B) :
    (∑ a, ∑ b, if P.PairFull H a b then 0 else μ a * μ b) ≤ 2 * K⁻¹ := by
  let p : Law A := ⟨μ,hμ.1,hμ.2⟩
  have hS : ∀ a, 0 < p a → a ∈ S := fun a h => hs a h.ne'
  have hf (D : Subgroup G) (hd : bits D.index ≤ K*B) :
      fail p (fun a => (P.rep a).Full D) ≤ K⁻¹ := by
    simpa using P.fail_full hnf p hS zero_le_one (C := 1) (fun a => (one_mul _).symm.le) hd
  have hh : p.E (fun a => fail p (P.PairFull H a)) ≤
      p.E (fun a => (if (P.rep a).Full H then 0 else 1) + K⁻¹) := by
    refine p.E_mono fun a ha => ?_
    by_cases h : (P.rep a).Full H
    · rw [ite_eq_left h,zero_add]
      refine le_trans ?_ (hf _ (P.kernel_room hi (hS a ha) hH))
      exact p.E_mono fun b _ => by simp [P.pair_iff,h]
    rw [ite_eq_right h]
    exact (fail_le _ _).trans (le_add_of_nonneg_right (by positivity))
  have he : p.E (fun a => fail p (P.PairFull H a)) ≤ 2*K⁻¹ := by
    rw [E_add,E_const] at hh
    rw [two_mul]
    exact hh.trans (add_le_add_left (hf H (by linarith)) _)
  simpa only [E,fail,mul_ite,mul_zero,mul_one,mul_sum,p] using he

theorem pair_decoder (hi : P.SmallImages S B) (hnf : P.NoFold μ S K B)
    (hμ : IsLaw μ) (hs : ∀ a, μ a ≠ 0 → a ∈ S) (hB : 0 ≤ B) (hK : 1 ≤ K) :
    ∃ f : A → Additive (G → ℂ) → A, ∀ b ∈ S,
      (∑ a, if f b (P.key a + P.key b) = a then 0 else μ a) ≤ K⁻¹ := by
  have hh (b : A) : ∃ f : Additive (G → ℂ) → A, b ∈ S →
      (∑ a, if f (P.key a + P.key b) = a then 0 else μ a) ≤ K⁻¹ := by
    by_cases hb : b ∈ S
    · obtain ⟨F,⟨_,hg,he⟩,hm⟩ := P.nofold_ker hi hnf hB hK hb
      let f := fun m => if h : ∃ a ∈ F, P.key a + P.key b = m then h.choose else P.triv
      have hf (a : A) (ha : a ∈ F) : f (P.key a + P.key b) = a := by
        have h : ∃ c ∈ F, P.key c + P.key b = P.key a + P.key b := ⟨a,ha,rfl⟩
        dsimp only [f]
        rw [dite_eq_left h]
        exact he _ h.choose_spec.1 a ha ((P.full_equivalent (hg _ h.choose_spec.1) (hg _ ha)).mpr
          (P.key_cancel_on_ker h.choose_spec.2))
      refine ⟨f,fun _ => le_trans ?_ hm⟩
      rw [← univ_inter (S \ F),← sum_ite_mem]
      refine sum_le_sum fun a _ => ?_
      by_cases ha : a ∈ F
      · simp [ha,hf a ha]
      by_cases h : a ∈ S
      · simp only [mem_sdiff,h,ha,not_false_eq_true,and_self,ite_true]
        split <;> simp [hμ.1 a]
      have h₀ : μ a = 0 := by_contra fun hn => h (hs a hn)
      simp [h₀]
    exact ⟨fun _ => P.triv,fun h => (hb h).elim⟩
  choose f hf using hh
  exact ⟨f,hf⟩

end LogRank.GroupEntropy.Table
