module

public import LogRank.Interaction.Transport.Fibers

/-! Conditional distributions of twisting labels. -/

@[expose] public section
noncomputable section
namespace LogRank.Interaction
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {Q V A : Type} [Group Q] [AddCommGroup V]
  (ρ : Q →* AddMonoid.End V) (σ : Q →* Equiv.Perm A)

def TransitiveAt (S : Finset A) (x : V) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∃ g : Q, ρ g x = x ∧ σ g a = b

namespace Twists
variable [Fintype V] (T : Twists V A) (S : Finset A) [Nonempty ↥S]

def mixture : Law V := (uniform ↥S).bind fun a => T.lift a.val

theorem mix_atom {u : V} (hu : 0 < T.mixture S u) :
    ∃ a ∈ S, 1 / ((S.card:ℝ)*(T.fiber a).card) ≤ T.mixture S u := by
  obtain ⟨a,_,ha⟩ := (bind_pos_iff _ _ u).mp hu
  refine ⟨a.val,a.property,?_⟩
  rw [mixture,bind_apply]
  refine le_trans ?_ (single_le_sum (f := fun b : ↥S =>
    uniform _ b * T.lift b.val u)
    (fun b _ => mul_nonneg ((uniform _).nn b) ((T.lift b.val).nn u)) (mem_univ a))
  rw [uniform_apply,Fintype.card_coe,← one_mul (1:ℝ),mul_div_mul_comm,one_mul]
  exact mul_le_mul_of_nonneg_left (T.lift_atom a.val ha) (by positivity : (0:ℝ) ≤ 1 / (S.card:ℝ))

lemma mix_info {m : ℝ} (hm : ∀ a ∈ S,
    (S.card:ℝ)*(T.fiber a).card ≤ exp m) :
    ∀ u, 0 < T.mixture S u → -log (T.mixture S u) ≤ m := by
  intro u hu
  obtain ⟨a,ha,hh⟩ := T.mix_atom S hu
  rw [neg_le,← exp_le_exp,exp_log hu,exp_neg,← one_div]
  have hs := card_pos.mpr (show S.Nonempty from ⟨a,ha⟩)
  have ht := card_pos.mpr (show (T.fiber a).Nonempty from
    let v := Classical.arbitrary ↥(T.fiber a)
    ⟨v.val,v.property⟩)
  exact (one_div_le_one_div_of_le (by positivity) (hm a ha)).trans hh

variable [Fintype Q]

omit [Fintype V] in
lemma fix_average {x : V} {a b : A} {g : Q} (hg : ρ g x = x)
    (he : σ g a = b) (f : V → A → ℝ) :
    (uniform Q).E (fun t => f (ρ t x) (σ t a)) =
    (uniform Q).E (fun t => f (ρ t x) (σ t b)) := by
  rw [uniform_E,uniform_E]
  apply congrArg (· / (Fintype.card Q:ℝ))
  symm
  refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun t => ?_
  change _ = f (ρ (t * g) x) (σ (t * g) a)
  rw [act_mul,hg,map_mul,Equiv.Perm.mul_apply,he]

omit [Fintype Q] in
lemma invariant_average (hi : ∀ g a, σ g a ∈ S ↔ a ∈ S)
    (g : Q) (f : A → ℝ) :
    (uniform ↥S).E (fun a => f (σ g a.val)) = (uniform ↥S).E (fun a => f a.val) := by
  rw [uniform_E,uniform_E]
  apply congrArg (· / (Fintype.card ↥S:ℝ))
  let e : ↥S ≃ ↥S := (σ g).subtypeEquiv fun a => (hi g a).symm
  exact Fintype.sum_equiv e _ _ fun _ => rfl

theorem factor (hi : ∀ g a, σ g a ∈ S ↔ a ∈ S) {x : V}
    (ht : TransitiveAt ρ σ S x) {a : A} (ha : a ∈ S) (f : V → V → ℝ) :
    (uniform Q).E (fun g => (T.lift (σ g a)).E (f (ρ g x))) =
    (uniform Q).E (fun g => (T.mixture S).E (f (ρ g x))) := by
  let p := uniform ↥S
  let h (g : Q) (b : A) := (T.lift b).E (f (ρ g x))
  have hv (b : ↥S) : (uniform Q).E (fun g => h g (σ g a)) =
      (uniform Q).E (fun g => h g (σ g b.val)) := by
    obtain ⟨k,hk,hb⟩ := ht a ha b b.property
    exact fix_average ρ σ hk hb (fun y c => (T.lift c).E (f y))
  calc
    _ = p.E (fun b => (uniform Q).E fun g => h g (σ g b.val)) := by
      simp only [← hv,E_const]
      rfl
    _ = _ := by
      rw [E_comm]
      apply E_congr
      intro g _
      rw [mixture,E_bind]
      exact invariant_average σ S hi g (h g)

end Twists
end LogRank.Interaction
