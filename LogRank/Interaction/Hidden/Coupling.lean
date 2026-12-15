module
public import LogRank.Interaction.Hidden.Risk

/-!
# Uniformity in the coupling of the alternatives

The same law of noise works simultaneously for every observation space
and every coupling with the prescribed two joint marginals. The reference
law used in the Pinsker estimate is computed from the original transition.
-/

@[expose] public section
noncomputable section
namespace LogRank.Interaction.Hidden
open Entropy Entropy.Law Finset Real Heat
open scoped Classical

variable {Ω Δ G : Type} [Fintype Ω] [Fintype Δ] [Fintype G] [AddCommGroup G]
  {μ : Law Ω} {X Y : Ω → G} {θ : Law Δ} {T U V : Δ → G}

def predict (μ : Law Ω) (X Y : Ω → G) (ν : Law G) (x : G) : Law G :=
  (μ.condition (fun w => X w = x)).bind (channel ν Y)

lemma risk_eq (μ : Law Ω) (X Y : Ω → G) (ν : Law G) :
    risk μ (posterior μ X) Y ν =
    μ.E (fun w => (ν.shift (Y w)).KL (predict μ X Y ν (X w))) :=
  E_fiber μ X (fun t w => (ν.shift (Y w)).KL (predict μ X Y ν (X t)))
    (fun _ _ _ _ h => by rw [h])

lemma predict_AC (ν : Law G)
    (hu : θ.push (fun w => (T w,U w)) = μ.push (fun w => (X w,Y w))) (t : Δ) (ht : 0 < θ t) :
    (ν.shift (U t)).AC (predict μ X Y ν (T t)) := by
  have hh := ht.trans_le (θ.le_push (fun w => (T w,U w)) t)
  rw [hu] at hh
  obtain ⟨w, hw, he⟩ := (push_pos_iff _ _ _).mp hh
  obtain ⟨hx, hy⟩ := Prod.mk.inj he
  rw [← hx, ← hy]
  exact ac_bind _ (channel ν Y) (posterior_self μ X hw)

lemma E_predict (ν : Law G)
    (hu : θ.push (fun w => (T w,U w)) = μ.push (fun w => (X w,Y w))) :
    θ.E (fun w => (ν.shift (U w)).KL (predict μ X Y ν (T w))) =
    risk μ (posterior μ X) Y ν := by
  let f (p : G × G) := (ν.shift p.2).KL (predict μ X Y ν p.1)
  rw [risk_eq, ← E_push θ (fun w => (T w,U w)) f, hu, E_push]

lemma loss_coupled (ν : Law G)
    (hu : θ.push (fun w => (T w,U w)) = μ.push (fun w => (X w,Y w)))
    (hv : θ.push (fun w => (T w,V w)) = μ.push (fun w => (X w,Y w))) :
    loss θ U V ν ≤ 4 * risk μ (posterior μ X) Y ν := by
  let r (w : Δ) := predict μ X Y ν (T w)
  calc
    _ ≤ 2 * (θ.E (fun w => (ν.shift (U w)).KL (r w)) +
        θ.E (fun w => (ν.shift (V w)).KL (r w))) := by
      rw [← E_add, ← E_mul_left]
      refine θ.E_mono fun w hw => ?_
      rw [tv_shift]
      have ht := tv_triangle (ν.shift (U w)) (r w) (ν.shift (V w))
      rw [tv_comm (r w)] at ht
      refine (pow_le_pow_left₀ (tv_nonneg _ _) ht 2).trans ?_
      have hp : (ν.shift (U w)).AC (r w) := predict_AC ν hu w hw
      have hq : (ν.shift (V w)).AC (r w) := predict_AC ν hv w hw
      linarith only [sq_nonneg (tv (ν.shift (U w)) (r w) - tv (ν.shift (V w)) (r w)),
        tv_sq_le_KL hp, tv_sq_le_KL hq]
    _ = _ := by
      unfold r
      rw [E_predict ν hu, E_predict ν hv]
      ring

lemma coupled_tail {ν : Law G}
    (h : 4 * risk μ (posterior μ X) Y ν ≤ 1/32)
    (hu : θ.push (fun w => (T w,U w)) = μ.push (fun w => (X w,Y w)))
    (hv : θ.push (fun w => (T w,V w)) = μ.push (fun w => (X w,Y w))) :
    θ.prob (fun w => 1/2 < tv ν (ν.shift (V w - U w))) ≤ 1/8 := by
  linarith only [tail θ U V ν, loss_coupled ν hu hv, h]

end LogRank.Interaction.Hidden
