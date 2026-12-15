module
public import LogRank.Interaction.Hidden.Risk

/-!
# Laziness to compare an actual transition with its start

A common label pair (a,a) realizes the lazy branch. Its conditional
marginal is the prescribed law because a already has that property.
-/

@[expose] public section
noncomputable section
namespace LogRank.Interaction.Hidden
open Entropy Entropy.Law Finset Real Heat
open scoped Classical

variable {Ω G : Type} [Fintype Ω] [Fintype G] [AddCommGroup G]
  {μ : Law Ω} {X Y a b : Ω → G} {p : Law G} {m : ℝ}

omit [AddCommGroup G] in
lemma coin_push {u v : Ω → G} (hu : μ.push u = p) (hv : μ.push v = p) :
    (coin μ).push (either u v) = p := by
  apply ext_E
  intro f
  rw [E_push, E_coin]
  simp only [either, ite_true, Bool.false_eq_true, ite_false]
  rw [← E_push μ u f, ← E_push μ v f, hu, hv]
  ring

omit [Fintype G] [AddCommGroup G] in
lemma coin_bind (μ : Law Ω) (X : Ω → G) :
    μ.bind (fun w => coin (posterior μ X w)) = coin μ := by
  apply ext_E
  intro f
  rw [E_bind, coin, E_pair]
  simp_rw [coin, E_pair]
  rw [μ.E_comm (uniform Bool) (fun w i => (posterior μ X w).E (fun y => f (i,y)))]
  exact (uniform Bool).E_congr fun i _ => E_posterior μ X (fun y => f (i,y))

lemma lazy_move (hstep : ∀ w, 0 < μ w → Y w - X w = b w - a w)
    (ha : ∀ w, 0 < μ w → (posterior μ X w).push a = p)
    (hb : ∀ w, 0 < μ w → (posterior μ X w).push b = p)
    (t : Ω) (ht : 0 < μ t) :
    Move p p (X t) (coin (posterior μ X t)) (either X Y) (either a a) (either a b) := by
  refine ⟨coin_push (ha t ht) (ha t ht), coin_push (ha t ht) (hb t ht), ?_⟩
  rintro ⟨i,w⟩ hw
  have hp := pos_of_mul_pos_right hw ((uniform Bool).nn i)
  obtain ⟨hwpos, he⟩ := (posterior_pos_iff μ X ht w).mp hp
  cases i <;> simp [either, ← he, hstep w hwpos]

lemma lazy_drop (hm : 1 ≤ m) (hp : ∀ z, 0 < p z → -log (p z) ≤ m)
    (hstation : μ.push X = μ.push Y)
    (hstep : ∀ w, 0 < μ w → Y w - X w = b w - a w)
    (ha : ∀ w, 0 < μ w → (posterior μ X w).push a = p)
    (hb : ∀ w, 0 < μ w → (posterior μ X w).push b = p)
    (ν : Law G) :
    144 * m * potential (μ.push X) (advance p p ν) + loss μ X Y ν ≤
      144 * m * potential (μ.push X) ν := by
  have h := potential_drop hm hp (lazy_move hstep ha hb) ν
  rw [coin_bind, coin_push rfl hstation.symm] at h
  linarith only [h, loss_risk_coin μ X Y ν X]

end LogRank.Interaction.Hidden
