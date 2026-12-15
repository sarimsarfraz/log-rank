module

public import LogRank.GroupTests.Family
public import LogRank.GroupTests.Fuse

/-! Applying the finite product test and fusion estimates at all sufficiently
large indices. The list size and every retained mass bound are uniform
in the index, even though dimensions and alphabets may change. -/

@[expose] public section
noncomputable section
open scoped Classical
open Filter Finset

namespace LogRank.GroupTests

open GroupClosure GroupEntropy Parent

variable {X : Model} {I : Type} [Fintype I] [DecidableEq I]
  {k : ℕ} {E F : Event X I} {H : Region X} {D : Source X}
  {w g : Finset I → Label X I} {V S : Finset (Finset I)} {e f J K : Finset I}
  {a b a' b' : Label X I} {Z : TestEvent w}

/-- A pair of proposed labels has a positive mass of test successes
on every retained input. No new partition is needed to state this. -/
def Retained (E : Event X I) (D : Source X) (H : Region X) (V : Finset (Finset I))
    (w g : Finset I → Label X I) (e f : Finset I) (a b : Label X I) (Z : TestEvent w) : Prop :=
  ∃ t : ℝ, 0 < t ∧ ∀ᶠ i in U, ∀ x, E i x →
    Step (D i) i (H i) (values w i x) (parts V e) (parts V f) (g e i x) (g f i x)
      (a i x) (b i x) (Z i x) t

lemma Retained.transfer (hr : Retained E D H V w g e f a b Z)
    (hf : Refines F E) (ha : Agrees F a a') (hb : Agrees F b b') :
    Retained F D H V w g e f a' b' Z := by
  obtain ⟨t, ht, hr⟩ := hr
  refine ⟨t, ht, ?_⟩
  filter_upwards [hf, ha, hb, hr] with i hf ha hb hr x hx
  rw [← ha x hx, ← hb x hx]
  exact hr x (hf x hx)

lemma Retained.same (hr : Retained E D H V w g e f a b Z) :
    SameKey E (g e) (g f) a b := by
  obtain ⟨_, _, hr⟩ := hr
  exact hr.mono fun _ hi x hx => (hi x hx).key

lemma Stored.apart (hs : Stored E H k V S w g) (he : e ∈ S) (hf : f ∈ S)
    (hj : J ∈ S) (hk : K ∈ S) (hd : Disjoint e f) (hd' : Disjoint J K) (hu : J ∪ K = e ∪ f)
    (hr : Retained E D H V w g e f (g J) (g K) Z) :
    Rich E (w := w) (fun i x ω => Z i x ω ∧
      1 ≤ ‖colour D H V w g i x ω e * colour D H V w g i x ω f -
        colour D H V w g i x ω J * colour D H V w g i x ω K‖) := by
  obtain ⟨t, ht, hr⟩ := hr
  have hu' : parts V J ∪ parts V K = parts V e ∪ parts V f := by
    rw [← (hs.pieces J hj).aligned.parts_union, ← (hs.pieces e he).aligned.parts_union, hu]
  refine ⟨t, ht, ?_⟩
  filter_upwards [hr, hs.placed e he, hs.placed f hf, hs.placed J hj, hs.placed K hk]
    with i hr h₁ h₂ h₃ h₄ x hx
  exact (hr x hx).apart (h₁ x hx) (h₂ x hx) (h₃ x hx) (h₄ x hx)
    (hs.blocks.parts_disjoint hd) (hs.blocks.parts_disjoint hd') hu'

lemma late_lists (X : Model) {ε : ℝ} (hε : 0 < ε) (n : ℕ) (hn : 1 ≤ n) :
    ∃ R : ℕ, 1 ≤ R ∧ ∀ᶠ i in U, KeyLists (X.key i) (X.p i) n R ε := by
  obtain ⟨l, _, h⟩ := Table.broad_lists X.d X.hd ε hε
  refine ⟨(2*n)^l, Nat.one_le_pow _ _ (by omega), ?_⟩
  filter_upwards [eventually_large_K X (threshold X.d 1)] with i hi
  let s := X.atIndex i
  exact h _ _ s.P s.hB zero_le_one hi.le (fun a => (s.supp a).mpr) s.size s.images s.flat
    s.law (fun a => (one_mul _).symm.le) n hn

lemma Stored.change_pair [Nonempty I] (hs : Stored E H k V S w g) (hD : Cheap D)
    (hE : Large E) (hz : Rich E Z) (hl : ∀ i x ω, Z i x ω → live D H V S w g i x ω)
    (he : e ∈ S) (hf : f ∈ S) (hd : Disjoint e f) :
    ∃ (F : Event X I) (a b : Label X I), Large F ∧ Refines F E ∧
      Valid F a ∧ Valid F b ∧ Retained F D H V w g e f a b Z := by
  obtain ⟨c, hc, _, hE⟩ := hE
  obtain ⟨m, C, hC, hg⟩ := (hs.pieces e he).valid
  obtain ⟨n, B, _, hh⟩ := (hs.pieces f hf).valid
  have h₁ := cert_mono hg (le_max_left C B)
  have h₂ := cert_mono hh (le_max_right C B)
  obtain ⟨α, hα, hz⟩ := hz
  obtain ⟨N, u, hu, ht⟩ := uniform_tests (Finset I) (show 0 < α / 8 by positivity)
  obtain ⟨ε, hε, h⟩ := fuse _ _ _ _ (hC.trans (le_max_left C B)) hc hα hu
  have hp := Fintype.card_pos (α := I)
  obtain ⟨R, hR, hlist⟩ := late_lists X hε (2 * Fintype.card I + m + n) (by omega)
  obtain ⟨β, B', t, hβ, hB', ht', h⟩ := h R hR
  let M := Fintype.card I + m + n
  have hw : ∀ᶠ i in U, ∃ (F : Input X I i → Prop) (a b : Input X I i → X.A i),
      β ≤ mass (X.p i) F ∧ (∀ x, F x → E i x ∧
        Step (D i) i (H i) (values w i x) (parts V e) (parts V f)
          (g e i x) (g f i x) (a x) (b x) (Z i x) t) ∧
      KeyCert (X.key i) (X.p i) F a M B' ∧ KeyCert (X.key i) (X.p i) F b M B' := by
    filter_upwards [h₁, h₂, hE, hz, hlist, (hs.pieces e he).coords, (hs.pieces f hf).coords,
      hs.placed e he, hs.placed f hf, hD ε hε, hs.admissible.pair_rare ε hε,
      (eventually_ge_atTop N).filter_mono Nat.hyperfilter_le_atTop]
      with i h₁ h₂ hE hz hlist hj hk hr hs' hc hp hi
    exact h (D i) i (H i) (values w i) (parts V e) (parts V f) m n (E i) (g e i) (g f i)
      e f (Z i) (X.atIndex i).law hc hp.le hr hs' (fun x => ht i hi _ (values w i x) _) hz
      (fun x ω hx => ⟨hl i x ω hx e he, hl i x ω hx f hf⟩)
      hlist hE h₁ h₂ hj hk hd (hs.blocks.parts_disjoint hd)
  obtain ⟨F, hw⟩ := late_choice hw
  obtain ⟨a, hw⟩ := late_choice hw
  obtain ⟨b, hw⟩ := late_choice hw
  exact ⟨F, a, b, large_of_bound hβ (hw.mono fun _ hi => hi.1),
    hw.mono (fun _ hi x hx => (hi.2.1 x hx).1),
    ⟨M, B', hB', hw.mono fun _ hi => hi.2.2.1⟩, ⟨M, B', hB', hw.mono fun _ hi => hi.2.2.2⟩,
    t, ht', hw.mono fun _ hi x hx => (hi.2.1 x hx).2⟩

end LogRank.GroupTests
