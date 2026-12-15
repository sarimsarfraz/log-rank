module

public import LogRank.AgreementSpec
public import LogRank.Fusion.Corners
public import LogRank.Fusion.Index

/-!
# Agreement of representations and uniqueness of offsets

Intersections of coordinate sets support predictors by averaging over a
resampling outside one set. A certified output on the original event has
unnormalized marginal at most `C² p`. This implies uniqueness of an additive
offset up to a small exceptional mass under the no-fold hypothesis.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace LogRank

open Parent Fusion

namespace Agreement

variable {A I : Type} [Fintype A] [Fintype I] [DecidableEq I] {p : A → ℝ}

omit [Fintype A] [Fintype I] in
theorem blend_left (K : Finset I) (x w y : I → A) :
    blend K (blend K x w) y = blend K x y := by
  funext i
  by_cases hi : i ∈ K <;> simp [blend, hi]

/-- A pair sharing the coordinates in `K` hits `E` twice with probability
at least the square of the probability of `E`. -/
theorem resample (hp : IsLaw p) (E : (I → A) → Prop) (K : Finset I) :
    mass p E ^ 2 ≤ avg (iid p) (fun y ↦ mass p (fun x ↦ E x ∧ E (blend K x y))) := by
  let q := iid (I := I) p
  have hq : IsLaw q := law_iid hp
  let f := fun z w ↦ mark (E (blend K z w))
  let F := fun x ↦ avg q (fun y ↦ mark (E x ∧ E (blend K x y)))
  calc
    _ = avg q (fun z ↦ avg q (f z)) ^ 2 := by
      rw [mass_avg, ← avg_blend hp K (fun x ↦ mark (E x))]
    _ ≤ avg q (fun z ↦ avg q (f z) ^ 2) := sq_avg_le hq _
    _ = avg q (fun z ↦ avg q (fun w ↦ F (blend K z w))) := by
      simp only [sq, avg_mul_avg, F, blend_left, mark_and, f]
    _ = avg q F := avg_blend hp K F
    _ = _ := by
      unfold F
      rw [avg_comm]
      simp only [mass_avg, q]

omit [Fintype A] [Fintype I] in
theorem uses_inter {J : Finset I} {g : (I → A) → A} (hg : Uses J g)
    (K : Finset I) (y : I → A) : Uses (J ∩ K) (fun x ↦ g (blend K x y)) := by
  intro x z he
  apply hg
  intro i hi
  by_cases hk : i ∈ K
  · simp only [blend, ite_eq_left hk, he i (mem_inter.mpr ⟨hi, hk⟩)]
  · simp only [blend, ite_eq_right hk]

variable [AddCommGroup A] {E : (I → A) → Prop} {g : (I → A) → A} {m : ℕ} {C K : ℝ}

/-- The visible marginal of a certificate is dominated by `C²` times the
one-coordinate reference law. One factor is paid for completing a visible
input, the second for the density of completed outputs. -/
theorem certified_avg (hp : IsLaw p) (hC : 1 ≤ C) (hg : Cert p E g m C)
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

/-- Delete labels of total mass at most `1/K` to avoid a prescribed
nonzero difference. If the difference is absent no deletion is needed. -/
theorem selector {S : Finset A} (hs : ∀ a, a ∈ S ↔ p a ≠ 0)
    (hK : 0 < K) (hfold : NoFold p S K) (t : A) (ht : t ≠ 0) :
    ∃ F : Finset A, (∀ a ∈ F, ∀ b ∈ F, a - b ≠ t) ∧
      avg p (fun a ↦ mark (a ∉ F)) ≤ 1 / K := by
  have hm (F : Finset A) : avg p (fun a ↦ mark (a ∉ F)) = ∑ a ∈ S \ F, p a := by
    simp only [avg, mark, mul_ite, mul_one, mul_zero, ← sum_filter]
    symm
    apply sum_subset
    · intro a ha
      exact mem_filter.mpr ⟨mem_univ _, (mem_sdiff.mp ha).2⟩
    · intro a ha hn
      by_contra he
      exact hn (mem_sdiff.mpr ⟨(hs a).mpr he, (mem_filter.mp ha).2⟩)
  by_cases hd : ∃ a ∈ S, ∃ b ∈ S, t = a - b
  · obtain ⟨F, _, hu, hmass⟩ := hfold {t} (by simpa)
    refine ⟨F, ?_, ?_⟩
    · intro a ha b hb he
      have heq := hu a ha b hb (by
        rw [he]
        exact AddSubgroup.subset_closure (mem_singleton_self t))
      exact ht (he.symm.trans (sub_eq_zero.mpr heq))
    · rw [hm]
      simpa using hmass
  · exact ⟨S, fun a ha b hb he ↦ hd ⟨a, ha, b, hb, he.symm⟩,
      by rw [hm]; simp [hK.le]⟩

end Agreement

theorem agreement_theorem : AgreementTheorem := by
  intro A I _ _ _ _ p E g h J K hp hg hh he
  let event := fun (y x : I → A) ↦ E x ∧ E (blend K x y)
  obtain ⟨y, _, hy⟩ := univ.exists_max_image (fun y ↦ mass p (event y)) univ_nonempty
  refine ⟨fun x ↦ g (blend K x y), Agreement.uses_inter hg K y, ?_⟩
  have hq : IsLaw (iid (I := I) p) := law_iid hp
  calc
    _ ≤ avg (iid p) (fun z ↦ mass p (event z)) := Agreement.resample hp E K
    _ ≤ avg (iid (I := I) p) (fun _ ↦ mass p (event y)) :=
      avg_mono hq (fun z ↦ hy z (mem_univ z))
    _ = mass p (event y) := avg_const hq _
    _ ≤ _ := by
      rw [mass_avg, mass_avg]
      apply avg_mono hq
      intro x
      apply mark_mono
      intro hx
      exact ⟨hx.1, (he x hx.1).trans
        ((blend_preserves_left hh x y).symm.trans (he _ hx.2).symm)⟩

theorem identity_theorem : IdentityTheorem := by
  intro A _ _ p hp
  refine ⟨Sum.inl (), fun _ _ ↦ True, fun x u ↦ Sum.elim x u,
    fun x u _ ↦ ⟨trivial, rfl, sum_join x u⟩, ?_, ?_⟩
  · intro x _
    simpa using (law_iid (I := Fin 0) hp).2.symm.le
  · apply (cap_iff _ _ _ _).mp
    intro F _
    rw [avg_join p F]
    simp

theorem offset_theorem : OffsetTheorem := by
  intro A I _ _ _ _ p S K E g h m n C D hp hs hK hfold hC hD hg hh t ht he
  obtain ⟨F, hf, hmass⟩ := Agreement.selector hs hK hfold t ht
  let f := fun a ↦ mark (a ∉ F)
  have hf0 (a) : 0 ≤ f a := mark_nonneg _
  have hbound (x) :
      mark (E x) ≤ mark (E x) * f (g x) + mark (E x) * f (h x) := by
    by_cases hx : E x
    · rw [mark_true hx, one_mul, one_mul]
      by_cases hgf : g x ∈ F
      · have hhf : h x ∉ F := fun hhf ↦ hf _ hgf _ hhf (he x hx)
        rw [show f (h x) = 1 from mark_true hhf]
        exact le_add_of_nonneg_left (hf0 _)
      · rw [show f (g x) = 1 from mark_true hgf]
        exact le_add_of_nonneg_right (hf0 _)
    · simp [hx]
  rw [mass_avg]
  apply (avg_mono (law_iid hp) hbound).trans
  rw [avg_add]
  refine (add_le_add (Agreement.certified_avg hp hC hg f hf0)
    (Agreement.certified_avg hp hD hh f hf0)).trans ?_
  rw [← add_mul, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left hmass (add_nonneg (sq_nonneg _) (sq_nonneg _))

end LogRank
