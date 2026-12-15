module
public import LogRank.Ordered.Peeling

/-! Sparse removal retaining both area and conditional success probability. -/
@[expose] public section
noncomputable section
namespace LogRank.SpanWalk
open Finset Ordered TwoThirds
open scoped Classical

variable {X Y Z I : Type} {S A U : Finset X} {T B V : Finset Y}
  {a b c d k l m n p q r t D : ℕ}

variable {P E : X → Y → Prop} {R L M h J : ℕ}

private lemma arithmetic {a x y z u v p q e : ℕ}
    (ha : 4*(y+z) ≤ 3*a)
    (he : a = e + y + z)
    (hs : L*x ≤ J*e + M)
    (hu : 4^h*L*u ≤ 4^h*(L*(4*R*p) + J*y) + 3^h*L*y + 4^h*4^h*M)
    (hv : 4^h*L*v ≤ 4^h*(L*(4*R*q) + J*z) + 3^h*L*z + 4^h*4^h*M) :
    4^(h+1)*L*(x+u+v) ≤
      4^(h+1)*(L*(4*R*(p+q)) + J*a) + 3^(h+1)*L*a + 4^(h+1)*4^(h+1)*M := by
  have h₁ := Nat.mul_le_mul_left (4^h) hs
  have h₂ := Nat.mul_le_mul_left (3^h*L) ha
  have h₃ : 4^h*M ≤ 4^h*4^h*M :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by positivity))
  rw [pow_succ,pow_succ]
  have he' := congrArg ((4^h*J) * ·) he
  linarith only [h₁,h₂,h₃,he',hu,hv,show 0 ≤ 4^h*4^h*M from Nat.zero_le _]

lemma peel_density (hp : Detected P R) (hr : 0 < R)
    (he : ∀ U ⊆ S, ∀ V ⊆ T, (∀ x ∈ U, ∀ y ∈ V, ¬P x y) → L * mass U V E ≤ J*(U.card*V.card) + M)
    (h : ℕ) :
    4^h*L*mass S T E ≤ 4^h*(L*(4*R*mass S T P)+J*(S.card*T.card)) +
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
      have hl := arithmetic hs ha.symm (he U hu V hv hfree) h₁ h₂
      rw [mass_decomp E hu hv] at hl
      have hp' : mass U (T \ V) P + mass (S \ U) T P ≤ mass S T P := by
        have := mass_decomp P hu hv
        omega
      exact hl.trans (by gcongr)
    · have hh := Nat.mul_le_mul_left (4^(h+1)*L) ((mass_le E S T).trans (le_of_not_ge hd))
      refine hh.trans ?_
      rw [mul_add (4^(h+1)),← mul_assoc (4^(h+1)) L]
      omega


theorem retain (hp : Detected P (2^p))
    (hP : 2^(b+p+5)*mass S T P < S.card*T.card)
    (hE : S.card*T.card ≤ 2^b*mass S T E) :
    ∃ U ⊆ S, ∃ V ⊆ T, Large S T U V (7*(b+3)) ∧
      U.card*V.card ≤ 2^(b+3)*mass U V E ∧ ∀ x ∈ U, ∀ y ∈ V, ¬P x y := by
  let v := b+3
  by_contra hn
  have he (U : Finset X) (hu : U ⊆ S) (V : Finset Y) (hv : V ⊆ T)
      (hh : ∀ x ∈ U, ∀ y ∈ V, ¬P x y) :
      2^(7*v)*mass U V E ≤ 4^(3*v)*(U.card*V.card) + S.card*T.card := by
    by_cases hl : Large S T U V (7*v)
    · have h : 2^v*mass U V E ≤ U.card*V.card := le_of_not_ge fun h =>
        hn ⟨U,hu,V,hv,hl,h,hh⟩
      rw [show (2:ℕ)^(7*v) = 4^(3*v)*2^v by rw [pow_mul,pow_mul,← mul_pow]; norm_num,mul_assoc]
      exact (Nat.mul_le_mul_left _ h).trans (Nat.le_add_right _ _)
    exact (Nat.mul_le_mul_left _ (mass_le E U V)).trans
      ((le_of_not_ge hl).trans (Nat.le_add_left _ _))
  have ht : 2^v*mass S T E ≤ 2^v*(4*2^p*mass S T P) + 3*(S.card*T.card) := by
    have h₁ : 2^(7*v) = 4^(3*v)*2^v := by rw [pow_mul,pow_mul,← mul_pow]; norm_num
    have h₂ : 3^(3*v)*2^v ≤ 4^(3*v) := by
      rw [pow_mul,pow_mul,← mul_pow]
      exact Nat.pow_le_pow_left (by norm_num) _
    have hh := peel_density hp (by positivity) he (3*v)
    rw [h₁] at hh
    apply Nat.le_of_mul_le_mul_left (c := 4^(3*v)*4^(3*v)) _ (by positivity)
    have hm := Nat.mul_le_mul_right (4^(3*v)*(S.card*T.card)) h₂
    linarith only [hh,hm]
  unfold v at ht
  rw [pow_add] at ht
  rw [pow_add,pow_add] at hP
  linarith only [ht,hP,hE,Nat.zero_le (S.card*T.card)]

end LogRank.SpanWalk
