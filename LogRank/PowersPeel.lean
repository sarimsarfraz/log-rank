module
public import LogRank.PowersPeel.Cost

/-!
# Alternating-side rank reductions give deterministic protocols

The one-stage protocol exchanges two deletion labels and uses the
given continuation on the resulting cell. Repeating with a fixed
global bound on label lengths charges the terminal budget only once.
-/
@[expose] public section
noncomputable section
namespace LogRank.PowersPeel
open Finset Fractional Real
open scoped Classical

variable {X Y : Type} {f : X → Y → Bool} {g : Bool → ℝ} {S : Finset X} {T : Finset Y}
variable {A : ℝ} {B R r n : ℕ}

lemma Choice.mono (h : Choice g f S T A B) (hn : B ≤ n) : Choice g f S T A n :=
  h.imp_left (fun hv => hv.mono hn)

lemma step (hg : Function.Injective g) (hR : rk g f S T ≤ R) (hr : rk g f S T ≤ r)
    (hc : ∀ U ⊆ S, ∀ W ⊆ T, r < 2 * rk g f U W → Choice g f U W A B)
    (ht : ∀ U ⊆ S, ∀ W ⊆ T, 2 * rk g f U W ≤ r → On f U W B) :
    On f S T (B + bits R A) := by
  obtain ⟨U,hu,W,hw,h₁,h₂,he⟩ := compress hg f S T
  have hb := Nat.pow_le_pow_right (by decide : 0 < 2) hR
  have hs := small_of_card A (h₁.trans hb) (h₂.trans hb)
  have hd := ready hr hc ht
  exact he _ (deletion (fun _ hx _ hy => hd _ (hx.trans hu) _ (hy.trans hw)) hs).exchange

theorem peel : Peel := by
  intro X Y g hg f S T R A B hr hrk ha hc ht
  refine ⟨_,step hg hrk hrk hc ht,?_⟩
  rw [Nat.cast_add]
  exact add_le_add le_rfl (bits_bound hr ha)

lemma iterations (hg : Function.Injective g) (hR : rk g f S T ≤ R)
    (hc : ∀ U ⊆ S, ∀ W ⊆ T, 2 ≤ rk g f U W → Choice g f U W A B)
    (n : ℕ) (hn : rk g f S T ≤ 2^n) : On f S T (B + 2 + n*bits R A) := by
  induction n generalizing S T with
  | zero =>
    rw [pow_zero] at hn
    exact (direct g hg f S T).mono (by omega)
  | succ n ih =>
    rw [Nat.succ_mul,← Nat.add_assoc]
    refine step hg hR hn ?_ ?_
    · intro U hu W hw hh
      have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_pos n)
      rw [pow_one] at hp
      exact (hc U hu W hw (by omega)).mono (by omega)
    intro U hu W hw hh
    rw [pow_succ'] at hh
    exact ih ((rk_mono hu hw).trans hR)
      (fun _ hx _ hy => hc _ (hx.trans hu) _ (hy.trans hw)) (by omega)

theorem iterate : Iterate := by
  intro X Y g hg f S T R A B hr hrk ha hc
  have h := iterations hg hrk hc _ (hrk.trans (Nat.le_pow_clog (by decide) R))
  refine ⟨_,h,?_⟩
  push_cast
  linarith only [iteration_cost hr ha]

end LogRank.PowersPeel
