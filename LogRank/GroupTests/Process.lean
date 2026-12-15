module

public import LogRank.GroupTests.Change
public import LogRank.GroupClosure.Repartition

/-!
# Simultaneous phase separation

Identify the two output labels of a swap with the preselected
representatives of their new supports. The probability of passing
all prior tests and the new separation is still bounded below. A
finite induction therefore produces a single input and sample
working for all disjoint pairs.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.GroupTests

open GroupClosure

variable {X : Model} {I : Type} [Fintype I] [DecidableEq I]
  {k : ℕ} {E : Event X I} {H : Region X} {D : Source X}
  {w g : Finset I → Label X I} {V S : Finset (Finset I)} {e f : Finset I}
  {a b : Label X I} {Z : TestEvent w}

lemma Stored.match_pair (hs : Stored E H k V S w g) (hm : Maximal X k) (hE : Large E)
    (he : e ∈ S) (hf : f ∈ S) (hd : Disjoint e f)
    (ha : Valid E a) (hb : Valid E b) (hkey : SameKey E (g e) (g f) a b) :
    ∃ F, Large F ∧ Refines F E ∧ ∃ J ∈ S, ∃ K ∈ S,
      Disjoint J K ∧ J ∪ K = e ∪ f ∧ Agrees F a (g J) ∧ Agrees F b (g K) := by
  obtain ⟨F, J, K, a', b', hF, hFE, hd', hu, hc, hc', hp, hq, ha', hb'⟩ :=
    repartition hm hE hs.blocks hs.indivisible (hs.pieces e he) (hs.pieces f hf)
      (hs.sizes e he) (hs.sizes f hf) hd ha hb hkey
  have hj : J ∈ S := hs.closed F hF hFE (mem_available.mpr ⟨hc, a', hp⟩)
  have hk : K ∈ S := hs.closed F hF hFE (mem_available.mpr ⟨hc', b', hq⟩)
  obtain ⟨M, hM, hMF, h₁⟩ := hp.unique ((hs.pieces J hj).shrink hFE) hF
  obtain ⟨N, hN, hNM, h₂⟩ := (hq.shrink hMF).unique
    ((hs.pieces K hk).shrink (hMF.trans hFE)) hM
  have hNF := hNM.trans hMF
  exact ⟨N, hN, hNF.trans hFE, J, hj, K, hk, hd', hu,
    (ha'.shrink hNF).trans (h₁.shrink hNM), (hb'.shrink hNF).trans h₂⟩

def Separated (S : Finset (Finset I)) (z : Finset I → ℂ) (e f : Finset I) : Prop :=
  Disjoint e f → ∃ J ∈ S, ∃ K ∈ S, Disjoint J K ∧ J ∪ K = e ∪ f ∧
    1 ≤ ‖z e * z f - z J * z K‖

variable [Nonempty I]

lemma Stored.rewire (hs : Stored E H k V S w g) (hm : Maximal X k) (hD : Cheap D)
    (hE : Large E) (hz : Rich E Z) (hl : ∀ i x ω, Z i x ω → live D H V S w g i x ω)
    (he : e ∈ S) (hf : f ∈ S) :
    ∃ F, Large F ∧ Refines F E ∧ Rich F (w := w)
      (fun i x ω => Z i x ω ∧ Separated S (colour D H V w g i x ω) e f) := by
  by_cases hd : Disjoint e f
  · obtain ⟨F, a, b, hF, hFE, ha, hb, hr⟩ := hs.change_pair hD hE hz hl he hf hd
    obtain ⟨L, hL, hLF, J, hj, K, hk, hd', hu, ha', hb'⟩ :=
      (hs.shrink hFE).match_pair hm hF he hf hd ha hb hr.same
    have hLE := hLF.trans hFE
    have h := (hs.shrink hLE).apart he hf hj hk hd hd' hu (hr.transfer hLF ha' hb')
    exact ⟨L, hL, hLE, h.weaken fun _ _ _ hx =>
      ⟨hx.1, fun _ => ⟨J, hj, K, hk, hd', hu, hx.2⟩⟩⟩
  exact ⟨E, hE, .refl _, hz.weaken fun _ _ _ hx => ⟨hx, fun h => (hd h).elim⟩⟩

lemma Stored.process (hs : Stored E H k V S w g) (hm : Maximal X k) (hD : Cheap D)
    (hE : Large E) (hinit : Rich E (live D H V S w g))
    (P : Finset (Finset I × Finset I)) (hp : P ⊆ S ×ˢ S) :
    ∃ F, Large F ∧ Refines F E ∧ Rich F (w := w) (fun i x ω =>
      live D H V S w g i x ω ∧
      ∀ p ∈ P, Separated S (colour D H V w g i x ω) p.1 p.2) := by
  induction P using Finset.induction_on with
  | empty => exact ⟨E, hE, .refl _, hinit.weaken fun _ _ _ h => ⟨h, by simp⟩⟩
  | @insert p P _ ih =>
    obtain ⟨F, hF, hf, hall⟩ := ih ((subset_insert _ _).trans hp)
    obtain ⟨ha, hb⟩ := mem_product.mp (hp (mem_insert_self p P))
    obtain ⟨L, hL, hl, hz⟩ :=
      (hs.shrink hf).rewire hm hD hF hall (fun _ _ _ h => h.1) ha hb
    refine ⟨L, hL, hl.trans hf, hz.weaken fun i x ω h => ⟨h.1.1, ?_⟩⟩
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact h.2
    exact h.1.2 q hq

/-- The Ramsey obstruction is now deterministic, on one finite realization. -/
theorem realize (hm : Maximal X k) (hD : Cheap D) (he : Large E) (hv : Blocks E V w)
    (hi : Indivisible E V w) :
    ∃ (S : Finset (Finset I)) (z : Finset I → ℂ),
      available E V w k ⊆ S ∧ (∀ e ∈ S, e.card = k ∧ ‖z e‖ = 1) ∧
      (∀ e ∈ S, ∀ f ∈ S, Disjoint e f →
        ∃ a ∈ S, ∃ b ∈ S, Disjoint a b ∧ a ∪ b = e ∪ f ∧
          1 ≤ ‖z e * z f - z a * z b‖) := by
  obtain ⟨F, H, S, g, hF, hs, hstored, hz⟩ := prepare he hv hi k D
  obtain ⟨L, hL, _, h⟩ := hstored.process hm hD hF hz (S ×ˢ S) (by rfl)
  obtain ⟨i, x, ω, _, hall⟩ := h.realize hL
  exact ⟨S, colour D H V w g i x ω, hs,
    fun e h => ⟨hstored.sizes e h, GroupFusion.phase_unit _⟩,
    fun e he f hf => hall (e, f) (mem_product.mpr ⟨he, hf⟩)⟩

end LogRank.GroupTests
