module
public import LogRank.Interaction.Orbit.Volume
public import LogRank.Heat.Posterior

/-!
# Periods of coset masses

The lifted period group is controlled without any quotient
measurability or choice of representatives. Unnormalized coset
masses sum to the order of the subgroup.
-/

@[expose] public section
noncomputable section
namespace LogRank.Interaction.Orbit
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {V : Type} [AddCommGroup V] [Fintype V] (P : Law V) (H : AddSubgroup V)

def cosetMass (v : V) : ℝ := P.prob (fun x => v - x ∈ H)

theorem mass_nn (v : V) : 0 ≤ cosetMass P H v := P.prob_nn _

theorem mass_ge (v : V) : P v ≤ cosetMass P H v := P.prob_ge _ (by simp)

theorem mass_total : ∑ v, cosetMass P H v = (Nat.card H:ℝ) := by
  have h (x : V) : ∑ v, (if v-x ∈ H then (1:ℝ) else 0) = (Nat.card H:ℝ) := by
    calc
      _ = ∑ y, if y ∈ H then (1:ℝ) else 0 := by
        refine Fintype.sum_equiv (Equiv.addRight x).symm _ _ fun v => ?_
        simp [sub_eq_add_neg]
      _ = _ := by
        rw [sum_boole,← Fintype.card_subtype,Nat.card_eq_fintype_card]
  simp only [cosetMass,prob_E,← E_sum]
  have he := P.E_congr (f := fun x => ∑ v, if v-x ∈ H then (1:ℝ) else 0)
    (g := fun _ => (Nat.card H:ℝ)) (fun x _ => h x)
  rw [E_const] at he
  exact he

def periods : AddSubgroup V where
  carrier := {v | ∀ x, cosetMass P H (x+v) = cosetMass P H x}
  zero_mem' x := by simp
  add_mem' := by
    intro a b ha hb x
    rw [← add_assoc,hb,ha]
  neg_mem' := by
    intro a ha x
    exact (ha (x + -a)).symm.trans (by simp)

theorem periods_cost {m : ℝ} (hp : ∀ x, 0 < P x → -log (P x) ≤ m) :
    volume (periods P H) ≤ volume H + m := by
  obtain ⟨x,hx⟩ := P.exists_pos
  let J := periods P H
  have h : (Nat.card J:ℝ) * P x ≤ Nat.card H := by
    calc
      _ ≤ (Nat.card J:ℝ) * cosetMass P H x :=
        mul_le_mul_of_nonneg_left (mass_ge P H x) (Nat.cast_nonneg _)
      _ = ∑ y : J, cosetMass P H (x+y) := by
        have hh (y : J) : cosetMass P H (x+y) = cosetMass P H x := y.property x
        simp only [hh,sum_const,card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
      _ ≤ ∑ y : V, cosetMass P H (x+y) := by
        rw [← Fintype.sum_subtype_add_sum_subtype (fun y => y ∈ J)]
        exact le_add_of_nonneg_right (sum_nonneg fun _ _ => mass_nn P H _)
      _ = _ := (Equiv.sum_comp (Equiv.addLeft x) (cosetMass P H)).trans (mass_total P H)
  have hc := log_le_log (mul_pos (card_pos J) hx) h
  rw [log_mul (card_pos J).ne' hx.ne'] at hc
  change log (Nat.card J:ℝ) ≤ log (Nat.card H:ℝ) + m
  linarith only [hp x hx,hc]

end LogRank.Interaction.Orbit
