module

public import LogRank.GroupTests.Weights
public import LogRank.GroupTests.Events
public import LogRank.GroupFusion

/-!
# A finite phase change with fixed vertex probes

The incoming edges must have disjoint domains and disjoint sets of
vertices. No partition is prescribed for a proposal. After identifying
its two parts, the retained event implies separation of the four phases.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.GroupTests

open GroupEntropy GroupFusion TensorTest Parent Fusion

variable {G A V : Type} [Group G] [Fintype G] [Fintype A] [Fintype V] [DecidableEq V]
  {P : Table G A} {p : A → ℝ}

structure Step (D : Data P p) (n : ℕ) (H : Subgroup G) (w : V → A) (S T : Finset V)
    (a b c d : A) (Z : Ω P n w → Prop) (t : ℝ) : Prop where
  eligible : D.eligible H a b
  key : P.key a + P.key b = P.key c + P.key d
  atom : D.Q a b c d ≠ 0
  mass : t ≤ avg (family (tests P n w)).p (fun ω => mark (Z ω ∧
    Changed (scalar D n H w S a ω * scalar D n H w T b ω)
      (edgeEval (tests P n w) (S ∪ T) ω (proposed D H w (S ∪ T) a b (c,d)))))

lemma Step.apart {D : Data P p} {n : ℕ} {H : Subgroup G} {w : V → A} {S T J K : Finset V}
    {a b c d : A} {Z : Ω P n w → Prop} {t : ℝ} (h : Step D n H w S T a b c d Z t)
    (ha : Realized P H w S a) (hb : Realized P H w T b)
    (hc : Realized P H w J c) (hd : Realized P H w K d)
    (hst : Disjoint S T) (hjk : Disjoint J K) (hu : J ∪ K = S ∪ T) :
    t ≤ avg (family (tests P n w)).p (fun ω => mark (Z ω ∧
      1 ≤ ‖phase (scalar D n H w S a ω) * phase (scalar D n H w T b ω) -
        phase (scalar D n H w J c ω) * phase (scalar D n H w K d ω)‖)) := by
  have hr := ha.pair hb hst h.eligible.2 (D.key _ _ h.eligible.1)
  refine h.mass.trans (avg_mono (family (tests P n w)).law fun ω => mark_mono ?_)
  rintro ⟨hz, hx⟩
  rw [proposed_mul D n h.eligible.1 h.atom hr hc hd hjk hu] at hx
  exact ⟨hz, changed_factors hx⟩

/-- The constants depend only on the incoming rates and test guarantee. -/
theorem fuse (C c α u : ℝ) (hC : 1 ≤ C) (hc : 0 < c) (hα : 0 < α) (hu : 0 < u) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ R : ℕ, 1 ≤ R → ∃ β B t : ℝ, 0 < β ∧ 1 ≤ B ∧ 0 < t ∧
    ∀ {G A I V : Type} [Group G] [Fintype G] [Fintype A] [Fintype I] [DecidableEq I]
      [Fintype V] [DecidableEq V] {P : Table G A} {p : A → ℝ}
      (D : Data P p) (n : ℕ) (H : Subgroup G) (w : (I → A) → V → A) (S T : Finset V)
      (m l : ℕ) (E : (I → A) → Prop) (g h : (I → A) → A) (J K : Finset I)
      (Z : ∀ z, Ω P n (w z) → Prop),
    IsLaw p → D.cost ≤ ε → avg p (fun a => avg p (fun b => mark (¬ P.PairFull H a b))) ≤ ε →
    (∀ z, E z → Realized P H (w z) S (g z)) → (∀ z, E z → Realized P H (w z) T (h z)) →
    (∀ z, Good (edge (tests P n (w z)) (S ∪ T)) (u ^ 2) (α / 8)) →
    (∀ z, E z → α ≤ avg (family (tests P n (w z))).p (fun ω => mark (Z z ω))) →
    (∀ z ω, Z z ω → scalar D n H (w z) S (g z) ω ≠ 0 ∧ scalar D n H (w z) T (h z) ω ≠ 0) →
    KeyLists P.key p (2 * Fintype.card I + m + l) R ε →
    c ≤ mass p E → KeyCert P.key p E g m C → KeyCert P.key p E h l C →
    Uses J g → Uses K h → Disjoint J K → Disjoint S T →
    ∃ (F : (I → A) → Prop) (a b : (I → A) → A),
      β ≤ mass p F ∧ (∀ z, F z → E z ∧ Step D n H (w z) S T (g z) (h z) (a z) (b z) (Z z) t) ∧
      KeyCert P.key p F a (Fintype.card I + m + l) B ∧
      KeyCert P.key p F b (Fintype.card I + m + l) B := by
  obtain ⟨δ, hδ, hf⟩ := group_phase_fusion C c α u hC hc hα hu
  let ε := min δ (δ / (2 * (1 + (u * α / 8) ^ 2)))
  have hε : 0 < ε := by unfold ε; positivity
  refine ⟨ε, hε, ?_⟩
  intro R hR
  obtain ⟨β, B, t, hβ, hB, ht, hf⟩ := hf R hR
  refine ⟨β, B, t, hβ, hB, ht, ?_⟩
  intro G A I V _ _ _ _ _ _ _ P p D n H w S T m l E g h J K Z hp hd hpair
    hg hh hp₀ hz hx hl hE hcg hch hug huh hjk hst
  have hb := D.budget_small H hp (sq_nonneg (u * α / 8))
    (hd.trans (min_le_right _ _)) (hpair.trans (min_le_right _ _))
  have hl' : KeyLists P.key p (2 * Fintype.card I + m + l) R δ := by
    intro J _ _ hj j
    obtain ⟨L, hL, hm⟩ := hl J hj j
    exact ⟨L, hL, hm.trans (min_le_left _ _)⟩
  obtain ⟨F, a, b, hm, hs, ha, hb⟩ := hf A I _ P.key p D.Q (D.eligible H)
    (fun a b => ‖D.mean a b‖ ^ 2) m l E g h J K
    (fun z => ∀ v : ↥(S ∪ T), Coords P (w z) v) (fun z => edge (tests P n (w z)) (S ∪ T)) Z
    (fun z ω => scalar D n H (w z) S (g z) ω * scalar D n H (w z) T (h z) ω)
    (fun z e => (proposed D H (w z) (S ∪ T) (g z) (h z) e).ofLp)
    hp D.swap (fun _ _ => sq_nonneg _) hb (fun z he hv =>
      ready D n hp hv.1 ((hg z he).pair (hh z he) hst hv.2 (D.key _ _ hv.1)) _ _
        (hp₀ z) (hz z he) (fun ω hω => mul_ne_zero (hx z ω hω).1 (hx z ω hω).2))
    hl' hE hcg hch hug huh hjk
  refine ⟨F, a, b, hm, ?_, ha, hb⟩
  intro z he
  obtain ⟨he, hv, hk, hq, hm⟩ := hs z he
  exact ⟨he, hv, hk, (ht.trans_le hq).ne', hm⟩

end LogRank.GroupTests
