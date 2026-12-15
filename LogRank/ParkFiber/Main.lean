module
public import LogRank.ParkFiber.Channel

/-! Fixed-sum data processing for independent noisy marks. -/
@[expose] public section
noncomputable section
namespace LogRank.Park
open Entropy Entropy.Law Finset Real
open scoped Classical

open Heat Marton LogRank.Dyadic

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- Compare the channel output with two independent unshifted noises,
then keep only the sum in the residual divergence. -/
theorem fixed_sum_general (Y : Law G) (hY : ∀ z, 0 < Y z) (X : Law G) (h : G) :
    X.H - condH (X.pair (Y.pair Y)) (fun t => (t.1+t.2.1,h-t.1+t.2.2)) Prod.fst +
        D (Y ⊛ Y) h ≤ X.E (fun a => D Y a + D Y (h-a)) := by
  have hac : (X.bind (Fiber.channel Y h)).AC (Y.pair Y) :=
    fun _ _ => mul_pos (hY _) (hY _)
  have hr := KL_push_le hac (fun t => t.1+t.2)
  rw [Fiber.sum_channel,pair_sum] at hr
  have hk (a : G) : (Fiber.channel Y h a).KL (Y.pair Y) = D Y a + D Y (h-a) :=
    KL_pair _ _ (fun _ _ => hY _) (fun _ _ => hY _)
  have he := KL_chain X (Fiber.channel Y h) (Y.pair Y)
  rw [Fiber.channel_info] at he
  simp only [hk] at he
  rw [he]
  exact add_le_add le_rfl hr

/-- In exponent two, translating the second observation by the fixed
sum turns the two marks into independent noisy views of one input. -/
theorem fixed_sum (hb : ∀ a : G, a+a=0) (Y : Law G) (hY : ∀ z, 0 < Y z)
    (X : Law G) (h : G) :
    X.H - condH (X.pair (Y.pair Y)) (fun t => (t.1+t.2.1,t.1+t.2.2)) Prod.fst +
        D (Y ⊛ Y) h ≤ X.E (fun a => D Y a + D Y (h-a)) := by
  have h₁ : condH (X.pair (Y.pair Y)) (Fiber.output h) Prod.fst ≤
      condH (X.pair (Y.pair Y)) Fiber.obs Prod.fst :=
    condH_mono _ (fun x y _ _ => (Fiber.translate hb h x y).mp) _
  exact (add_le_add (sub_le_sub_left h₁ X.H) le_rfl).trans (fixed_sum_general Y hY X h)

end LogRank.Park
