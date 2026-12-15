module
public import LogRank.Ordered.Clear

/-! Quantitative removal with an explicit loss on the two remainder rectangles. -/
@[expose] public section
noncomputable section
namespace LogRank.Ordered
open Finset
open scoped Classical

variable {X Y Z W : Type} {S A U : Finset X} {T B V : Finset Y}
  {a b c d k l m n r t : ℕ} {s : ℕ → X → Y → ℝ}

variable {P E : X → Y → Prop} {R L M h : ℕ}

private lemma arithmetic {a x y z u v p q : ℕ}
    (ha : 4*(y+z) ≤ 3*a)
    (hs : L*x ≤ M)
    (hu : 4^h*L*u ≤ 4^h*L*(4*R*p) + 3^h*L*y + 4^h*4^h*M)
    (hv : 4^h*L*v ≤ 4^h*L*(4*R*q) + 3^h*L*z + 4^h*4^h*M) :
    4^(h+1)*L*(x+u+v) ≤
      4^(h+1)*L*(4*R*(p+q)) + 3^(h+1)*L*a + 4^(h+1)*4^(h+1)*M := by
  have h₁ := Nat.mul_le_mul_left (4^h) hs
  have h₂ := Nat.mul_le_mul_left (3^h*L) ha
  have h₃ : 4^h*M ≤ 4^h*4^h*M :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by positivity))
  rw [pow_succ,pow_succ]
  linarith only [h₁,h₂,h₃,hu,hv,show 0 ≤ 4^h*4^h*M from Nat.zero_le _]

lemma peel (hp : Detected P R) (hr : 0 < R)
    (he : ∀ U ⊆ S, ∀ V ⊆ T, (∀ x ∈ U, ∀ y ∈ V, ¬P x y) → L * mass U V E ≤ M)
    (h : ℕ) :
    4^h*L*mass S T E ≤ 4^h*L*(4*R*mass S T P) +
      3^h*L*(S.card*T.card) + 4^h*4^h*M := by
  induction h generalizing S T with
  | zero =>
    simp only [pow_zero,one_mul]
    exact (Nat.mul_le_mul_left _ (mass_le E S T)).trans (by omega)
  | succ h ih =>
    by_cases hd : 4*R*mass S T P ≤ S.card*T.card
    · obtain ⟨U,hu,V,hv,hsize,hfree⟩ := clear hp hr hd
      have ha := mass_decomp (fun _ _ => True) hu hv
      simp only [mass_all] at ha
      have hs : 4*(U.card*(T \ V).card + (S \ U).card*T.card) ≤ 3*(S.card*T.card) := by omega
      have h₁ := ih (S := U) (T := T \ V)
        (fun A hA B hB => he A (hA.trans hu) B (hB.trans sdiff_subset))
      have h₂ := ih (S := S \ U) (T := T)
        (fun A hA B hB => he A (hA.trans sdiff_subset) B hB)
      have hl := arithmetic hs (he U hu V hv hfree) h₁ h₂
      rw [mass_decomp E hu hv] at hl
      have hp' : mass U (T \ V) P + mass (S \ U) T P ≤ mass S T P := by
        have := mass_decomp P hu hv
        omega
      exact hl.trans (by gcongr)
    · exact (Nat.mul_le_mul_left _ ((mass_le E S T).trans (le_of_not_ge hd))).trans (by omega)

/-- If every clean subrectangle carries at most a 2^(-7b) fraction of
the original area in E, then E has the following global bound. -/
theorem localize_mass (hp : Detected P R) (hr : 0 < R)
    (he : ∀ U ⊆ S, ∀ V ⊆ T, (∀ x ∈ U, ∀ y ∈ V, ¬P x y) →
      2^(7*b)*mass U V E ≤ S.card*T.card) :
    2^b*mass S T E ≤ 2^b*(4*R*mass S T P) + 2*(S.card*T.card) := by
  have h₁ : 2^(7*b) = 4^(3*b)*2^b := by
    rw [pow_mul,pow_mul,← mul_pow]
    norm_num
  have h₂ : 3^(3*b)*2^b ≤ 4^(3*b) := by
    rw [pow_mul,pow_mul,← mul_pow]
    exact Nat.pow_le_pow_left (by norm_num) _
  have hh := peel hp hr he (3*b)
  rw [h₁] at hh
  apply Nat.le_of_mul_le_mul_left (c := 4^(3*b)*4^(3*b)) _ (by positivity)
  have hm := Nat.mul_le_mul_right (4^(3*b)*(S.card*T.card)) h₂
  linarith only [hh,hm]

end LogRank.Ordered
