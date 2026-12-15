module
public import LogRank.ParkTwo.Exchange

/-! A fresh additive noise observed alongside a correlated input. -/
@[expose] public section
noncomputable section
namespace LogRank.Park.Two
open Entropy Entropy.Law Finset Real
open scoped Classical

open Heat Marton

variable {Ω A B C : Type} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]

variable {G : Type} [AddCommGroup G] [Fintype G]

def residual (μ : Law Ω) (X Y : Ω → G) (W : Law G) :=
  condH (μ.pair W) (fun t => Y t.1 + t.2) (fun t => X t.1)

omit [AddCommGroup G] in
theorem posterior_noise (μ : Law Ω) (F : Ω → A) (W : Law G) {t : Ω × G}
    (ht : 0 < μ.pair W t) :
    posterior (μ.pair W) (fun s => F s.1) t = (posterior μ F t.1).pair W := by
  ext u
  rw [posterior_apply _ _ ht,← push_eq_prob,push_fst,push_eq_prob,pair_apply,pair_apply,
    posterior_apply _ _ (pair_pos μ W ht).1,div_mul_eq_mul_div,ite_mul,zero_mul]

theorem push_noise (μ : Law Ω) (Y : Ω → G) (W : Law G) :
    (μ.pair W).push (fun t => Y t.1 + t.2) = μ.push Y ⊛ W := by
  apply ext_E
  intro f
  simp only [E_push,E_pair,E_conv]

theorem noise_condH (μ : Law Ω) (F : Ω → A) (Y : Ω → G) (W : Law G) :
    condH (μ.pair W) (fun t => F t.1) (fun t => Y t.1 + t.2) =
      μ.E (fun t => ((posterior μ F t).push Y ⊛ W).H) := by
  rw [condH_eq]
  refine ((μ.pair W).E_congr (g := fun t => ((posterior μ F t.1).push Y ⊛ W).H) ?_).trans ?_
  · intro t ht
    rw [posterior_noise μ F W ht,push_noise]
  simp only [E_pair,E_const]

omit [Fintype A] [AddCommGroup G] in
theorem fiber_ac (μ : Law Ω) (F : Ω → A) (Y : Ω → G) {t : Ω} (ht : 0 < μ t) :
    ((posterior μ F t).push Y).AC (μ.push Y) :=
  AC.push (fun s hs => ((posterior_pos_iff μ F ht s).mp hs).1) Y

theorem residual_lower (μ : Law Ω) (X Y : Ω → G) (W : Law G) (hXY : μ.push X = μ.push Y)
    {θ ε : ℝ} (h : ∀ U : Law G, U.AC (μ.push Y) → inter U W ≤ θ*U.H + ε) :
    inter (μ.push X) W + (1-θ)*condH μ Y X - ε ≤ residual μ X Y W := by
  have h₁ : μ.E (fun t => (1-θ)*((posterior μ X t).push Y).H + W.H - ε) ≤
      μ.E (fun t => ((posterior μ X t).push Y ⊛ W).H) := by
    refine μ.E_mono fun t ht => ?_
    have h' := h _ (fiber_ac μ X Y ht)
    unfold inter at h'
    linarith
  rw [E_sub,E_add,E_mul_left,E_const,E_const,← condH_eq] at h₁
  have h₂ := cond_swap (μ.pair W) (fun t => X t.1) (fun t => Y t.1+t.2)
  rw [push_fst,push_noise,noise_condH] at h₂
  have h₃ := cond_swap μ X Y
  rw [hXY] at h₃
  rw [add_left_cancel h₃] at h₁
  unfold inter residual
  rw [hXY] at h₂ ⊢
  linarith only [h₁,h₂]

/-- If the joint observation already has the law of an independent noisy sum,
the residual entropy after further noise is the usual one-observation loss. -/
theorem residual_sum (μ : Law Ω) (X Z : Ω → G) (p q W : Law G)
    (h : μ.push (fun t => (X t,Z t)) = (p.pair q).push (fun t => (t.1,t.1+t.2))) :
    residual μ X Z W = inter p (q ⊛ W) := by
  unfold residual inter
  rw [← condH_row]
  refine cond_transport _ _ _ _ _ _ ?_
  apply ext_E
  intro f
  have hh := congrArg (fun v : Law (G × G) =>
    v.E (fun t => W.E (fun w => f (t.2+w,t.1)))) h
  simp only [E_push,E_pair,E_conv,row,add_assoc] at hh ⊢
  exact hh

end LogRank.Park.Two
