module

public import LogRank.Fusion.Replace
public import LogRank.GroupFusion.Prune

/-! Choose deterministic heavy pairs and charge their output densities
against the reference kernel. -/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.GroupFusion

open Parent Fusion

variable {A I U X Y M : Type} [Fintype A] [AddCommMonoid M] {key : A → M}
  [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {p : A → ℝ} {Q : A → A → A → A → ℝ}
  {W : (I → A) → A → A → ℝ} {cost : A → A → ℝ}
  {E F : (I → A) → Prop} {g h a b : (I → A) → A}
  {C D τ ε t β : ℝ} {N R n : ℕ} (B : Batch A I U X Y)

omit [Fintype A] [DecidableEq I] [DecidableEq U] in
lemma replace_sound (hs : Sound key B E g h)
    (hu : ∀ z, F z → key (g z) + key (h z) = key (a z) + key (b z)) :
    Sound key (B.replace F a b) F a b := by
  intro z u hzu
  obtain ⟨hz, hok⟩ := hzu
  obtain ⟨_, hx, hy, ht⟩ := hs _ _ hok
  refine ⟨hz, repl_at _ _ _, repl_at _ _ _, ?_⟩
  have he : key (B.first z u B.i) + key (B.second z u B.j) =
      key (a z) + key (b z) := by rw [hx, hy, hu _ hz]
  exact (key_replace_totals key _ _ _ _ he).trans ht

lemma replace_bound (hp : IsLaw p) (hq : KeySwap key p Q)
    (hs : Sound key B E g h) (hb : B.Bounded p C) (hC : 0 ≤ C)
    (ht : 0 < t) (hD : C ≤ t * D)
    (hweight : ∀ z, F z → t ≤ Q (g z) (h z) (a z) (b z)) :
    (B.replace F a b).Bounded p D := by
  intro H hH
  apply le_of_mul_le_mul_left _ ht
  let A₀ := avg (iid p) (fun x => avg (iid p) (H x))
  have hA₀ : 0 ≤ A₀ := avg_nonneg (law_iid hp) (fun x => avg_nonneg (law_iid hp) (hH x))
  calc
    _ ≤ avg (iid p) (fun z => avg (iid p) (fun u =>
        mark (B.ok z u) * kernel Q B.i B.j H (B.first z u) (B.second z u))) := by
      simp only [← avg_smul, Batch.replace]
      apply avg₂_mono (law_iid hp) (law_iid hp)
      intro z u
      rw [mul_left_comm t]
      apply mark_le_mul
      · exact mul_nonneg (mark_nonneg _) (key_kernel_nonneg hq _ _ H hH _ _)
      · rintro ⟨hz, hok⟩
        obtain ⟨_, hx, hy, _⟩ := hs _ _ hok
        rw [mark_true hok, one_mul]
        apply key_kernel_atom hq _ _ _ hH
        rw [hx, hy]
        exact hweight z hz
    _ ≤ C * avg (iid p) (fun x => avg (iid p) (kernel Q B.i B.j H x)) :=
      hb _ (key_kernel_nonneg hq _ _ _ hH)
    _ ≤ C * A₀ := mul_le_mul_of_nonneg_left (key_kernel_bound hp hq _ _ H hH) hC
    _ ≤ t * (D * A₀) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hD hA₀

/-- The pair is chosen once per visible input. It is used for every
successful completion of that input. -/
lemma finish (hp : IsLaw p) (hq : KeySwap key p Q) (hw : KeyRetention p E g h Q W cost τ ε)
    (hs : Sound key B E g h) (hb : B.Bounded p C) (hC : 0 ≤ C)
    (hU : Fintype.card U = n)
    (hN : Fintype.card X + Fintype.card Y = N)
    (hfull : Fintype.card X + Fintype.card Y = Fintype.card I + n)
    (hl : KeyLists key p N R ε)
    (hβ : 0 < β) (ht : 0 < t)
    (hbudget : C * (3 * ε) + (R : ℝ) ^ 2 * t + 2 * β ≤ τ * avg (iid p) (B.share p))
    (hD : C ≤ t * D) (hD₀ : 0 ≤ D) (hDβ : 1 ≤ D * β) :
    ∃ (F : (I → A) → Prop) (a b : (I → A) → A),
      β ≤ mass p F ∧ (∀ z, F z → E z ∧
        key (g z) + key (h z) = key (a z) + key (b z) ∧ t ≤ W z (a z) (b z)) ∧
      KeyCert key p F a n D ∧ KeyCert key p F b n D := by
  let F := selected B p E W t β
  have hchoice (z : I → A) : ∃ a b, F z → t ≤ W z a b := by
    by_cases hz : F z
    · obtain ⟨a, b, hw'⟩ := hz.2.1
      exact ⟨a, b, fun _ => hw'⟩
    · exact ⟨g z, h z, fun he => (hz he).elim⟩
  choose a b hab using hchoice
  have hq' (z : I → A) (hz : F z) := (hab z hz).trans (hw.dominated z hz.1 _ _)
  have hswap (z : I → A) (hz : F z) := hq.preserves _ _ _ _ (ht.trans_le (hq' z hz)).ne'
  refine ⟨F, a, b, selected_mass B hp hq hw hs hC hb hN hl hβ.le ht.le hbudget,
    fun z hz => ⟨hz.1, hswap z hz, hab z hz⟩, ?_⟩
  apply certify (B.replace F a b) hU hfull
    (replace_sound B hs hswap) (replace_bound B hp hq hs hb hC ht hD hq')
  intro z hz
  rw [B.replace_share _ _ _ hz]
  exact hDβ.trans (mul_le_mul_of_nonneg_left hz.2.2 hD₀)

end LogRank.GroupFusion
