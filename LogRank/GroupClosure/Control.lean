module

public import LogRank.GroupClosure.Domain

/-!
# Marginal bounds on positive refinements

Certificates give the usual one-coordinate density bound. For two
descriptions on disjoint coordinate sets, a four-cycle estimate bounds
the mass of any exceptional pair event. This avoids assuming that the
two certified labels stay independent after conditioning.
-/

@[expose] public section
noncomputable section

namespace LogRank.GroupClosure
open Filter Finset Parent Fusion
open scoped Classical

section Finite

variable {A I M : Type} [Fintype A] [AddCommMonoid M] [Fintype I] [DecidableEq I]
  {p : A → ℝ} {E : (I → A) → Prop} {g h : (I → A) → A} {m n : ℕ} {C D : ℝ} {key : A → M}

/-- The visible marginal of a certificate is dominated by `C²` times the
one-coordinate reference law. One factor is paid for completing a visible
input, the second for the density of completed outputs. -/
theorem certified_avg (hp : IsLaw p) (hC : 1 ≤ C) (hg : KeyCert key p E g m C)
    (F : A → ℝ) (hF : ∀ a, 0 ≤ F a) :
    avg (iid p) (fun x ↦ mark (E x) * F (g x)) ≤ C^2 * avg p F := by
  obtain ⟨i, ok, Y, hY, hs, hc⟩ := hg
  have h0 : 0 ≤ C := by linarith
  let B := fun x ↦ avg (iid p) (fun u ↦ mark (ok x u) * F (Y x u i))
  have hl (x) : mark (E x) * F (g x) ≤ C * B x := by
    apply mark_le_mul (mul_nonneg h0 (avg_nonneg (law_iid hp)
      (fun u ↦ mul_nonneg (mark_nonneg _) (hF _))))
    intro hx
    have he (u) : mark (ok x u) * F (Y x u i) = mark (ok x u) * F (g x) := by
      by_cases ho : ok x u
      · rw [(hY x u ho).2.1]
      · simp [ho]
    have hb := mul_le_mul_of_nonneg_right (hs x hx) (hF (g x))
    rw [one_mul, avg_mark, mul_assoc] at hb
    simpa only [B, he, avg_mul] using hb
  have hu := (cap_iff _ _ _ _).mpr hc (fun y ↦ F (y i)) (fun _ ↦ hF _)
  rw [avg_coord hp i F] at hu
  have h := avg_mono (law_iid hp) hl
  rw [avg_smul] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hu h0).trans_eq (by rw [sq, mul_assoc]))

/-- The corner estimate turns the two marginal bounds into a
power-type estimate for any pair predicate. -/
theorem certified_pair (hp : IsLaw p) (hC : 1 ≤ C) (hD : 1 ≤ D)
    (hg : KeyCert key p E g m C) (hh : KeyCert key p E h n D)
    {J K : Finset I} (hJ : Uses J g) (hK : Uses K h) (hd : Disjoint J K)
    (bad : A → A → Prop) (he : ∀ x, E x → bad (g x) (h x)) :
    (mass p E)^4 ≤ C^2 * D^2 * avg p (fun a => avg p (fun b => mark (bad a b))) := by
  let q := iid (I := I) p
  have hq : IsLaw q := law_iid hp
  let f := fun x y => mark (E x) * (mark (E y) * mark (bad (g x) (h y)))
  have h₁ : (mass p E)^4 ≤ avg q (fun x => avg q (f x)) := by
    refine (corners hp E J).trans ?_
    rw [← avg_blend_pair p J f]
    refine avg₂_mono hq hq fun x y => ?_
    simp only [f,blend_preserves_left hJ,blend_preserves_right hK hd,← mark_and]
    exact mark_mono fun ⟨hx,ha,hb⟩ => ⟨ha,hb,he x hx⟩
  let t := fun a => avg q (fun y => mark (E y) * mark (bad a (h y)))
  have h₂ : avg q (fun x => avg q (f x)) ≤ C^2 * avg p t := by
    simp only [f,avg_smul]
    exact certified_avg hp hC hg t
      (fun _ => avg_nonneg hq fun _ => mul_nonneg (mark_nonneg _) (mark_nonneg _))
  have h₃ : avg p t ≤ D^2 * avg p (fun a => avg p (fun b => mark (bad a b))) := by
    rw [← avg_smul]
    exact avg_mono hp fun a => certified_avg hp hD hh (fun b => mark (bad a b))
      (fun _ => mark_nonneg _)
  rw [mul_assoc]
  exact h₁.trans (h₂.trans (mul_le_mul_of_nonneg_left h₃ (sq_nonneg C)))

end Finite

variable {X : Model} {I : Type} [Fintype I] [DecidableEq I]
  {E F : Event X I} {g h : Label X I} {J K : Finset I}

lemma Large.either (hE : Large E) (P : Event X I) :
    Large (fun i x => E i x ∧ P i x) ∨ Large (fun i x => E i x ∧ ¬P i x) := by
  obtain ⟨c,hc,_,he⟩ := hE
  have hh : ∀ᶠ i in U, c/2 ≤ mass (X.p i) (fun x => E i x ∧ P i x) ∨
      c/2 ≤ mass (X.p i) (fun x => E i x ∧ ¬P i x) := by
    filter_upwards [he] with i hi
    have heq : mass (X.p i) (E i) = mass (X.p i) (fun x => E i x ∧ P i x) +
        mass (X.p i) (fun x => E i x ∧ ¬P i x) := by
      unfold mass
      rw [← sum_add_distrib]
      exact sum_congr rfl fun x _ => by by_cases hp : P i x <;> simp [hp]
    rw [heq] at hi
    exact or_iff_not_imp_left.mpr fun hh => by linarith
  rcases Ultrafilter.eventually_or.mp hh with h|h
  · exact .inl (large_of_bound (by positivity) h)
  exact .inr (large_of_bound (by positivity) h)

/-- A pair exception has vanishing reference probability. -/
def RarePair (bad : ∀ i, X.A i → X.A i → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U,
    avg (X.p i) (fun a => avg (X.p i) (fun b => mark (bad i a b))) < ε

lemma Valid.avoid_pair (hg : Valid E g) (hh : Valid E h)
    (hJ : OnCoords g J) (hK : OnCoords h K) (hd : Disjoint J K)
    {bad : ∀ i, X.A i → X.A i → Prop} (hbad : RarePair (X := X) bad) (he : Large E) :
    ∃ F, Large F ∧ Refines F E ∧ ∀ᶠ i in U, ∀ x, F i x → ¬bad i (g i x) (h i x) := by
  let P := fun i x => bad i (g i x) (h i x)
  rcases he.either P with h|h
  · let H := fun i x => E i x ∧ P i x
    have hsub : Refines H E := Eventually.of_forall fun _ _ hx => hx.1
    obtain ⟨m,C,hC,hg'⟩ := hg.shrink hsub
    obtain ⟨n,D,hD,hh'⟩ := hh.shrink hsub
    obtain ⟨c,hc,_,hm⟩ := h
    have hcd := mul_pos (sq_pos_of_pos (zero_lt_one.trans_le hC))
      (sq_pos_of_pos (zero_lt_one.trans_le hD))
    obtain ⟨i,him,hgi,hhi,hu,hv,hi⟩ :=
      (hm.and (hg'.and (hh'.and (hJ.and (hK.and (hbad _ (div_pos (pow_pos hc 4) hcd))))))).exists
    have hb := certified_pair (X.atIndex i).law hC hD hgi hhi hu hv hd (bad i) (fun _ hx => hx.2)
    exact ((pow_le_pow_left₀ hc.le him 4).trans hb).not_gt ((lt_div_iff₀' hcd).mp hi) |>.elim
  exact ⟨_,h,Eventually.of_forall fun _ _ hx => hx.1,Eventually.of_forall fun _ _ hx => hx.2⟩

end LogRank.GroupClosure
