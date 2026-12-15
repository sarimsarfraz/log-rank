module

public import LogRank.Fusion.Corners
public import LogRank.Fusion.Index

/-! Combine two certificates before changing the designated outputs. -/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.Fusion

open Parent

variable {A I U V X Y : Type} [Fintype A]
  [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]
  [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {p : A → ℝ} {E : (I → A) → Prop} {g h : (I → A) → A}
  {C c : ℝ} {J K : Finset I}
  {ok₁ : (I → A) → (U → A) → Prop} {ok₂ : (I → A) → (V → A) → Prop}
  {L : (I → A) → (U → A) → (X → A)} {R : (I → A) → (V → A) → (Y → A)}

/-- Independent certificates have multiplicative output density caps. -/
lemma independent_cap (hp : IsLaw p) (hC : 0 ≤ C) (hl : Cap p ok₁ L C) (hr : Cap p ok₂ R C)
    (F : (X → A) → (Y → A) → ℝ) (hF : ∀ x y, 0 ≤ F x y) :
    avg (iid p) (fun x => avg (iid p) (fun y =>
      avg (iid p) (fun u => avg (iid p) (fun v =>
        mark (ok₁ x u ∧ ok₂ y v) * F (L x u) (R y v))))) ≤
      C ^ 2 * avg (iid p) (fun x => avg (iid p) (F x)) := by
  let G := fun x => avg (iid p) (F x)
  have hG (x : X → A) : 0 ≤ G x := avg_nonneg (law_iid hp) (hF x)
  calc
    _ = avg (iid p) (fun x => avg (iid p) (fun u => mark (ok₁ x u) *
          avg (iid p) (fun y => avg (iid p) (fun v => mark (ok₂ y v) *
            F (L x u) (R y v))))) := by
      apply avg_ext
      intro x
      rw [avg_comm]
      simp only [mark_and, mul_assoc, avg_smul]
    _ ≤ avg (iid p) (fun x => avg (iid p) (fun u =>
          C * (mark (ok₁ x u) * G (L x u)))) := by
      apply avg₂_mono (law_iid hp) (law_iid hp)
      intro x u
      rw [mul_left_comm C]
      exact mul_le_mul_of_nonneg_left (hr _ (hF _)) (mark_nonneg _)
    _ = C * avg (iid p) (fun x => avg (iid p) (fun u =>
          mark (ok₁ x u) * G (L x u))) := by simp only [avg_smul]
    _ ≤ C * (C * avg (iid p) G) := mul_le_mul_of_nonneg_left (hl G hG) hC
    _ = _ := by rw [sq, mul_assoc]

omit [Fintype I] [DecidableEq I] in
lemma independent_success (hp : IsLaw p)
    (hl : ∀ x, E x → 1 ≤ C * avg (iid p) (fun u => mark (ok₁ x u)))
    (hr : ∀ y, E y → 1 ≤ C * avg (iid p) (fun v => mark (ok₂ y v)))
    (z x y : I → A) :
    mark (E z ∧ E x ∧ E y) ≤ C ^ 2 *
      avg (iid p) (fun u => avg (iid p) (fun v => mark (E z ∧ ok₁ x u ∧ ok₂ y v))) := by
  by_cases he : E z ∧ E x ∧ E y
  · have hprod := mul_le_mul (hl x he.2.1) (hr y he.2.2) zero_le_one
      (zero_le_one.trans (hl x he.2.1))
    rw [mark_true he]
    simp only [he.1, true_and, mark_and]
    rw [← avg_mul_avg, sq, mul_mul_mul_comm]
    simpa only [one_mul] using hprod
  · rw [mark_false he]
    exact mul_nonneg (sq_nonneg _) (avg_nonneg (law_iid hp) fun _ =>
      avg_nonneg (law_iid hp) fun _ => mark_nonneg _)

/-- Auxiliary coordinates are a second visible-sized tuple, followed by
the two old auxiliary tuples. -/
lemma avg_aux (p : A → ℝ) (F : (I ⊕ U ⊕ V → A) → ℝ) :
    avg (iid p) F = avg (iid p) (fun w => avg (iid p) (fun u =>
      avg (iid p) (fun v => F (Sum.elim w (Sum.elim u v))))) := by
  simp only [avg_join]

/-- The visible input is `z`. Split it and the first auxiliary tuple
along `J` to recover two independent old inputs. -/
def assemble (J : Finset I) (E : (I → A) → Prop) (i : X) (j : Y)
    (ok₁ : (I → A) → (U → A) → Prop) (ok₂ : (I → A) → (V → A) → Prop)
    (L : (I → A) → (U → A) → (X → A)) (R : (I → A) → (V → A) → (Y → A)) :
    Batch A I (I ⊕ U ⊕ V) X Y where
  i := i
  j := j
  ok z a := E z ∧
    ok₁ (blend J z (fun t => a (.inl t))) (fun t => a (.inr (.inl t))) ∧
    ok₂ (blend J (fun t => a (.inl t)) z) (fun t => a (.inr (.inr t)))
  first z a := L (blend J z (fun t => a (.inl t))) (fun t => a (.inr (.inl t)))
  second z a := R (blend J (fun t => a (.inl t)) z) (fun t => a (.inr (.inr t)))

lemma assemble_bound (hp : IsLaw p) (hC : 0 ≤ C) (hl : Cap p ok₁ L C) (hr : Cap p ok₂ R C)
    (J : Finset I) (E : (I → A) → Prop) (i : X) (j : Y) :
    (assemble J E i j ok₁ ok₂ L R).Bounded p (C ^ 2) := by
  intro F hF
  simp only [assemble, avg_aux, Sum.elim_inl, Sum.elim_inr]
  have h := independent_cap hp hC hl hr F hF
  rw [← avg_blend_pair p J] at h
  refine le_trans ?_ h
  apply avg₂_mono (law_iid hp) (law_iid hp)
  intro z w
  apply avg₂_mono (law_iid hp) (law_iid hp)
  intro u v
  exact mul_le_mul_of_nonneg_right (mark_mono (fun h => h.2)) (hF _ _)

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
lemma assemble_mass (hp : IsLaw p) (hC : 0 < C)
    (hl : ∀ x, E x → 1 ≤ C * avg (iid p) (fun u => mark (ok₁ x u)))
    (hr : ∀ y, E y → 1 ≤ C * avg (iid p) (fun v => mark (ok₂ y v)))
    (J : Finset I) (i : X) (j : Y)
    (L : (I → A) → (U → A) → (X → A)) (R : (I → A) → (V → A) → (Y → A)) :
    mass p E ^ 4 / C ^ 2 ≤ avg (iid p) ((assemble J E i j ok₁ ok₂ L R).share p) := by
  apply (div_le_iff₀' (sq_pos_of_pos hC)).mpr
  refine (corners hp E J).trans ?_
  unfold Batch.share
  simp only [assemble, avg_aux, Sum.elim_inl, Sum.elim_inr]
  rw [← avg_smul]
  apply avg_mono (law_iid hp)
  intro z
  rw [← avg_smul]
  apply avg_mono (law_iid hp)
  intro w
  exact independent_success hp hl hr _ _ _

variable [AddCommGroup A]

omit [Fintype A] [DecidableEq U] [DecidableEq V] [DecidableEq X] [DecidableEq Y] in
lemma assemble_sound {i : X} {j : Y}
    (hl : ∀ x u, ok₁ x u → E x ∧ L x u i = g x ∧
        (∑ a, L x u a) = (∑ a, x a) + ∑ b, u b)
    (hr : ∀ y v, ok₂ y v → E y ∧ R y v j = h y ∧
        (∑ a, R y v a) = (∑ a, y a) + ∑ b, v b)
    (hg : Uses J g) (hh : Uses K h) (hd : Disjoint J K) :
    (assemble J E i j ok₁ ok₂ L R).Sound E g h := by
  intro z a ha
  obtain ⟨hz, hx, hy⟩ := ha
  obtain ⟨_, h₁, h₂⟩ := hl _ _ hx
  obtain ⟨_, h₃, h₄⟩ := hr _ _ hy
  refine ⟨hz, h₁.trans (blend_preserves_left hg _ _),
    h₃.trans (blend_preserves_right hh hd _ _), ?_⟩
  simp only [assemble, h₂, h₄, Fintype.sum_sum_type]
  rw [add_add_add_comm, sum_blend, add_assoc]

/-- A pair of certificates on disjoint visible coordinates gives a batch
with a positive total mass of successful completions. -/
lemma prepare (hp : IsLaw p) (hC : 0 < C) (hc : 0 < c) (hE : c ≤ mass p E)
    {m n : ℕ} (hl : Cert p E g m C) (hr : Cert p E h n C)
    (hg : Uses J g) (hh : Uses K h) (hd : Disjoint J K) :
    ∃ B : Batch A I (I ⊕ Fin m ⊕ Fin n) (I ⊕ Fin m) (I ⊕ Fin n),
      B.Sound E g h ∧ B.Bounded p (C ^ 2) ∧
      c ^ 4 / C ^ 2 ≤ avg (iid p) (B.share p) := by
  obtain ⟨i, ok₁, L, hs₁, hm₁, hb₁⟩ := hl
  obtain ⟨j, ok₂, R, hs₂, hm₂, hb₂⟩ := hr
  simp_rw [avg_mark] at hm₁ hm₂
  refine ⟨assemble J E i j ok₁ ok₂ L R, assemble_sound hs₁ hs₂ hg hh hd,
    assemble_bound hp hC.le ((cap_iff _ _ _ _).mpr hb₁) ((cap_iff _ _ _ _).mpr hb₂) _ _ _ _, ?_⟩
  exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ hc.le hE 4) (sq_nonneg C)).trans
    (assemble_mass hp hC hm₁ hm₂ J i j L R)

end LogRank.Fusion
