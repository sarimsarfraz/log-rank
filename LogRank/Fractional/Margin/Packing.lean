module
public import LogRank.Fractional.Margin.Profile
public import LogRank.Fractional.Margin.Sampling

/-!
# Packing many separated translates in a small set

Each mean has many approximating tuples. A tuple approximating one
mean cannot approximate a different mean. Counting the disjoint sets
of tuples gives a dimension-free bound.
-/
@[expose] public section
noncomputable section
namespace LogRank.Fractional.Margin
open Finset Real
open scoped Classical RealInnerProductSpace

variable {I J A : Type} [Fintype I] [Fintype J] [Fintype A] [Nonempty I]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {N δ : ℝ}

omit [InnerProductSpace ℝ V] in
lemma separated_samples {u v w : V} (hu : ‖w-u‖^2 < (δ/4)^2*N)
    (hv : ‖w-v‖^2 < (δ/4)^2*N) (hs : (δ/2)^2*N ≤ ‖u-v‖^2) : False := by
  have h := norm_sub_le (w-v) (w-u)
  rw [sub_sub_sub_cancel_left] at h
  have ht := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith only [hu,hv,hs,ht,sq_nonneg (‖w-u‖ - ‖w-v‖)]

theorem packing (w : A → I → J) (hw : ∀ a, Function.Injective (w a)) (v : J → V)
    (hv : ∀ j, ‖v j‖^2 ≤ N) (hn : 0 < N) (hd : 0 < δ)
    (hs : ∀ a b, a ≠ b → (δ/2)^2*N ≤ ‖avg (v ∘ w a) - avg (v ∘ w b)‖^2) :
    Fintype.card A * (Fintype.card I)^rounds δ ≤ 2 * (Fintype.card J)^rounds δ := by
  let t := rounds δ
  let W (a : A) := goodSamples (v ∘ w a) N (δ/4) t
  let U := (a : A) × W a
  let encode (p : U) (i : Fin t) : J := w p.1 (p.2.val i)
  have he : Function.Injective encode := by
    rintro ⟨a,x⟩ ⟨b,y⟩ hh
    change (fun i => w a (x.val i)) = (fun i => w b (y.val i)) at hh
    have eq : a = b := by
      by_contra hab
      have hx := (mem_filter.mp x.property).2
      have hy := (mem_filter.mp y.property).2
      have hc : (fun i => (v ∘ w a) (x.val i)) = (fun i => (v ∘ w b) (y.val i)) :=
        funext fun i => congrArg v (congrFun hh i)
      rw [hc] at hx
      exact separated_samples hx hy (hs a b hab)
    subst b
    have hxy : x = y := Subtype.ext (funext fun i => hw a (congrFun hh i))
    rw [hxy]
  have hcard := Fintype.card_le_of_injective encode he
  unfold U at hcard
  rw [Fintype.card_sigma,Fintype.card_fun,Fintype.card_fin] at hcard
  have ht : 2 ≤ (t:ℝ)*(δ/4)^2 := by unfold t; linarith only [rounds_bound hd]
  refine le_trans ?_ (Nat.mul_le_mul_left 2 hcard)
  rw [mul_sum]
  have h (a : A) : (Fintype.card I)^t ≤ 2 * Fintype.card (W a) := by
    rw [Fintype.card_coe]
    exact many_good_samples _ (fun i => hv (w a i)) hn t ht
  exact le_trans (by rw [sum_const,smul_eq_mul,card_univ]) (sum_le_sum fun a _ => h a)

end LogRank.Fractional.Margin
