module
public import LogRank.Switching.Chords
public import Mathlib.Analysis.Convex.Slope

/-!
# A degree-free geometric case of ordered sums

The graph of any strictly convex or strictly concave function of
one real variable has no repeated nonzero chord. No algebraicity,
smoothness or bound on the number of possible path positions is needed.
-/
@[expose] public section
noncomputable section
namespace LogRank.Switching
open Finset
open scoped Classical

variable {X Y : Type}

open Ordered

variable {S : Set ℝ} {f : ℝ → ℝ}

lemma chord_order {a b c d : ℝ} (hf : StrictConvexOn ℝ S f)
    (ha : a ∈ S) (hd : d ∈ S) (hab : a < b)
    (h₁ : b-a = d-c) (h₂ : f b - f a = f d - f c) : c ≤ a := by
  by_contra! hac
  have h₃ := hf.secant_strict_mono_aux2 ha hd hab (by linarith : b < d)
  have h₄ := hf.secant_strict_mono_aux3 ha hd hac (by linarith : c < d)
  rw [h₁,h₂] at h₃
  exact h₃.not_ge h₄.le

lemma chord_start {a b c d : ℝ} (hf : StrictConvexOn ℝ S f)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (hab : a ≠ b)
    (h₁ : b-a = d-c) (h₂ : f b - f a = f d - f c) : a = c := by
  rcases lt_or_gt_of_ne hab with ht|ht
  · exact le_antisymm (chord_order hf hc hb (by linarith : c < d) h₁.symm h₂.symm)
      (chord_order hf ha hd ht h₁ h₂)
  have hx : a-b = c-d := by linarith
  have hy : f a - f b = f c - f d := by linarith
  have hbc := chord_order hf hb hc ht hx hy
  have hda := chord_order hf hd ha (by linarith : d < c) hx.symm hy.symm
  linarith

theorem graph_unique (hf : StrictConvexOn ℝ S f ∨ StrictConcaveOn ℝ S f) :
    UniqueChords (fun a : ℝ × ℝ => a.1 ∈ S ∧ a.2 = f a.1) := by
  intro a b c d ha hb hc hd hne he
  have h₁ : b.1-a.1 = d.1-c.1 := congrArg Prod.fst he
  have h₂ : b.2-a.2 = d.2-c.2 := congrArg Prod.snd he
  rw [hb.2,ha.2,hd.2,hc.2] at h₂
  have hn : a.1 ≠ b.1 := by
    intro h
    exact hne (Prod.ext h.symm (by rw [hb.2,ha.2,h]))
  have hex : a.1 = c.1 := by
    rcases hf with hf|hf
    · exact chord_start hf ha.1 hb.1 hc.1 hd.1 hn h₁ h₂
    exact chord_start hf.neg ha.1 hb.1 hc.1 hd.1 hn h₁ (by simp only [Pi.neg_apply]; linarith)
  exact Prod.ext hex (by rw [ha.2,hc.2,hex])

theorem convex_graph_protocol [Fintype X] [Fintype Y] {s : ℕ → X → Y → ℝ × ℝ}
    {m c l r : ℕ} (hs : VectorSteps s m c)
    (h : ∀ y, ∃ (S : Set ℝ) (f : ℝ → ℝ),
      (StrictConvexOn ℝ S f ∨ StrictConcaveOn ℝ S f) ∧
      ∀ x, ∃ u v : ℝ, ∀ i ≤ m, (s i x y).1 + u ∈ S ∧
        (s i x y).2 + v = f ((s i x y).1 + u))
    (hl : l ≤ r) (hr : r ≤ m) :
    BobProtocol (delta s l r) (8192 * (Nat.clog 2 (2+m) + c)^3) := by
  refine unique_chord_protocol hs ?_ hl hr
  intro y
  obtain ⟨S,f,hf,hh⟩ := h y
  refine ⟨_,graph_unique hf,fun x => ?_⟩
  obtain ⟨u,v,hu⟩ := hh x
  exact ⟨(u,v),hu⟩

end LogRank.Switching
