module
public import LogRank.PPTSample.Basic

/-!
# Uniform expectations and restriction to an injective image
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Sample
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

lemma uniform_prod (F : A → B → ℝ) :
    (equiprobable A).E (fun a => (equiprobable B).E (F a)) =
      (equiprobable (A × B)).E (fun z => F z.1 z.2) := by
  simp only [equiprobable_E,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,
    ← Finset.mul_sum]
  ring

lemma restriction (g : A → B) (hg : Function.Injective g)
    (F : B → ℝ) (h : ∀ y, |F y| ≤ 1) :
    |(equiprobable B).E F - (equiprobable A).E (fun x => F (g x))| ≤
      2 * (1 - (Fintype.card A:ℝ) / Fintype.card B) := by
  let c := (equiprobable A).E (fun x => F (g x))
  have hc : |c| ≤ 1 := abs_le.mpr ⟨(equiprobable A).le_E_of_forall_le
    (fun x _ => (abs_le.mp (h (g x))).1), (equiprobable A).E_le_of_forall_le
    (fun x _ => (abs_le.mp (h (g x))).2)⟩
  let s := univ.image g
  have hz : (∑ y ∈ s, (F y - c)) = 0 := by
    rw [show s = univ.image g from rfl,sum_image hg.injOn, sum_sub_distrib,sum_const,
      card_univ,nsmul_eq_mul]
    dsimp only [c]
    rw [equiprobable_E]
    field_simp
    simp
  have he : (equiprobable B).E F - c = (1/(Fintype.card B:ℝ)) * ∑ y ∈ sᶜ, (F y - c) := by
    rw [← add_zero (∑ y ∈ sᶜ, (F y - c)),← hz,add_comm (∑ y ∈ sᶜ, (F y - c)),
      sum_add_sum_compl,← equiprobable_E,Law.E_sub,Law.E_const]
  have hb (y : B) : |F y-c| ≤ 2 :=
    (abs_sub _ _).trans ((add_le_add (h y) hc).trans_eq (by norm_num))
  change |(equiprobable B).E F - c| ≤ _
  rw [he,abs_mul,abs_of_nonneg (show 0 ≤ 1/(Fintype.card B:ℝ) by positivity)]
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (fun y _ => hb y))) (by positivity : 0 ≤ 1/(Fintype.card B:ℝ))).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_compl,show s.card = Fintype.card A from
    (card_image_of_injective _ hg).trans card_univ,
    Nat.cast_sub (Fintype.card_le_of_injective g hg)]
  field_simp

end LogRank.PPT.Sample
