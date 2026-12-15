module
public import LogRank.MonoidRows.Rigidity.Failures
public import LogRank.MonoidRows.Symmetry

/-!
# One set of source positions per sum

A single function works simultaneously for every pair of distinct output
indices. Its inputs are the source tuple and the sum, so all good pairs
with this sum are sent to the same set of positions.
-/
@[expose] public section
noncomputable section

namespace LogRank.MonoidRows
open Entropy Entropy.Law Stretched Finset Real
open scoped Classical

variable {G I : Type} [Fintype G] [AddCommMonoid G] [Fintype I] [DecidableEq I]
  {η : Law G} {K L : ℝ} {d D : ℕ}

theorem slot_exists (h : Scale d D (Fintype.card I) K L) (hs : small η K d)
    (hb : MonoidHeat.ShortBound η K d) (hdec : Decoder η K) :
    ∃ slot : (I → G) → G → Finset I, ∀ j k : I, j ≠ k →
      (draw η I).prob (fun t =>
        ¬ ((J η K t.1 (t.2 j)).card ≤ D ∧ (J η K t.1 (t.2 k)).card ≤ D ∧
          Disjoint (J η K t.1 (t.2 j)) (J η K t.1 (t.2 k)) ∧
          slot t.1 (t.2 j + t.2 k) = J η K t.1 (t.2 j) ∪ J η K t.1 (t.2 k))) ≤
        exp (-40 * (D:ℝ)^2) := by
  obtain ⟨dec,hd⟩ := hdec 1 (by rw [Nat.cast_one]; exact one_le_pow₀ h.hk)
  rw [MonoidHeat.walk_one] at hd
  refine ⟨fun x => Rigidity.slot D dec (J η K x) (fun i => Rigidity.weakList η L i x),?_⟩
  intro j k hjk
  refine le_trans ?_ (Rigidity.prob_irregular h hs hb hd hjk (rare_collision h hs hb hdec j k hjk))
  refine prob_mono_on _ fun _ _ hbad hg => ?_
  exact hbad ⟨hg.left.size,hg.right.size,hg.disj,hg.slot_eq⟩

end LogRank.MonoidRows
