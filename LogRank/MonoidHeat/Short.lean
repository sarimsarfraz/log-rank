module
public import LogRank.MonoidHeat.Bridge
public import LogRank.MonoidHeat.Scales
public import LogRank.MonoidHeat.Recovery

/-!
# Short observations without cancellation

The noise is the sum of finitely many independent lazy draws. Separation
of single-letter shifts bounds truncated information from below. The
upper bound uses a bounded comparison test and the common total of the
two tuples. Nothing in the proof requires a partial inverse for addition.
-/

@[expose] public section
noncomputable section
namespace LogRank.MonoidHeat
open Entropy Finset Real
open Heat (weak regular view truncH WeakScale)
open scoped Classical

variable {M Ω V I : Type} [Fintype M] [AddCommMonoid M]
  [Fintype Ω] [Fintype I] [DecidableEq I] {K d : ℝ}
  {η : Law M} {μ : Law Ω} {X Y : Ω → I → M} {E : Ω → Prop}

lemma score_compare (h : WeakScale K d (Fintype.card I))
    (hc : Coupling η μ X Y) (he : K ^ (-(1/100:ℝ)) ≤ μ.prob E)
    (J : Finset I) (i₀ : I)
    (hw : ∀ x, 0 < μ x → E x → ∀ i ∉ J, weak μ X (fun y => Y y i₀) K i x)
    (ν : Law M) {s : ℕ} (hs : K ≤ (s:ℝ)) :
    let f := score η ν s (cap K d (Fintype.card I))
    (μ.condition E).E (fun x => (channel η s (Y x i₀)).E (f (Y x i₀))) ≤
      (μ.condition E).E (fun x => (channel η s (∑ i ∈ J, X x i)).E (f (Y x i₀))) + 1 := by
  intro f
  have hh := (insert_both h.one hs (score_bound η ν s (cap_one h)) hc he J i₀ hw).trans
    (charge_cap h)
  rw [abs_sub_comm] at hh
  simp only [E_channel,f]
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans hh)

theorem short_estimate (h : WeakScale K d (Fintype.card I)) (hsep : Separated η K)
    (hc : Coupling η μ X Y) (he : K ^ (-(1/100:ℝ)) ≤ μ.prob E)
    (J : Finset I) (i₀ : I)
    (hr : ∀ x, 0 < μ x → E x → ∀ i, regular η K d (X x i) ∧ regular η K d (Y x i))
    (hw : ∀ x, 0 < μ x → E x → ∀ i ∉ J, weak μ X (fun y => Y y i₀) K i x)
    (F : Ω → V)
    (hf : ∀ x y, 0 < μ x → E x → 0 < μ y → E y → F x = F y →
      (∑ j ∈ J, X x j) = ∑ j ∈ J, X y j) :
    truncH (μ.condition E) F (fun x => Y x i₀) (log K/10) ≤
      1000 * d * log (2 * (↑(max 1 J.card):ℝ)) := by
  let m := max 1 J.card
  let n := Fintype.card I
  have hm : 1 ≤ m := le_max_left _ _
  have hmn : m ≤ n := max_le h.count J.card_le_univ
  let ν := reference η J.card
  let ρ := μ.condition E
  let A (x) := Y x i₀
  let U (x) := ∑ j ∈ J, X x j
  have hs (x) : 0 < ρ x → 0 < μ x ∧ E x :=
    (μ.condition_pos_iff E ((rpow_pos_of_pos h.K_pos _).trans_le he) x).mp
  have ha (x) (hx : 0 < ρ x) : exp (-(3*d*log K)) ≤ ν (A x) :=
    letter_lower η h J.card (hr x (hs x hx).1 (hs x hx).2 i₀).2
  have hu (x) (hx : 0 < ρ x) : exp (-(3*m*d*log K)) ≤ ν (U x) :=
    sum_lower η h (X x) J (fun j => (hr x (hs x hx).1 (hs x hx).2 j).1)
  have ha' (x) (hx : 0 < ρ x) : Fits ν (cap K d n) (A x) :=
    fits_cap h h.count (by simpa using ha x hx)
  have hu' (x) (hx : 0 < ρ x) : Fits ν (cap K d n) (U x) :=
    fits_cap h hmn (hu x hx)
  have hf' (x y) (hx : 0 < ρ x) (hy : 0 < ρ y) (hxy : F x = F y) : U x = U y :=
    hf x y (hs x hx).1 (hs x hx).2 (hs y hy).1 (hs y hy).2 hxy
  refine averaged η ρ A U (h.shrink hm hmn) ha hu fun t ht ht' => ?_
  have hmt : K ≤ ((m*t:ℕ):ℝ) := ht.trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_left t hm))
  have hb := info_bridge η ρ F A U (m*t) t (cap_one h) ha' hu' hf'
    (score_compare h hc he J i₀ hw ν hmt)
  have hl := recovery ρ F A h.one hsep ht ht' (Heat.conditioned_coordinate h.K_pos he hc.right i₀)
  exact (hl.trans (add_le_add hb le_rfl)).trans_eq (by ring)


/-- Truncated entropy of a target letter after observing a short sum
or the corresponding subtuple in a finite commutative monoid. -/
theorem short_bound (η : Law M) {K d : ℝ}
    (hK : 1 ≤ K) (hl : 1000 ≤ log K) (hd : 1 ≤ d) (hsep : Separated η K) :
    ShortBound η K d := by
  intro Ω I _ _ _ μ X Y E J i₀ hc hn he hr hw
  let _ : Nonempty I := ⟨i₀⟩
  have h : WeakScale K d (Fintype.card I) := ⟨hK,hl,hd,Fintype.card_pos,hn⟩
  constructor
  · exact short_estimate h hsep hc he J i₀ hr hw _ (fun _ _ _ _ _ _ h => h)
  exact short_estimate h hsep hc he J i₀ hr hw _ fun _ _ _ _ _ _ h =>
    sum_congr rfl fun i hi => congrFun h ⟨i,hi⟩

theorem ShortBound.weak (hs : ShortBound η K d) (hd : 0 ≤ d) : WeakBound η K d := by
  intro Ω I _ _ _ μ X Y E J i₀ hc hn he hr hw
  let _ : Nonempty I := ⟨i₀⟩
  have h := Heat.short_cost_le hd Fintype.card_pos J.card_le_univ
  obtain ⟨h₁,h₂⟩ := hs Ω I μ X Y E J i₀ hc hn he hr hw
  exact ⟨h₁.trans h,h₂.trans h⟩

theorem weak_bound (η : Law M) {K d : ℝ}
    (hK : 1 ≤ K) (hl : 1000 ≤ log K) (hd : 1 ≤ d) (hsep : Separated η K) :
    WeakBound η K d := (short_bound η hK hl hd hsep).weak (zero_le_one.trans hd)

end LogRank.MonoidHeat
