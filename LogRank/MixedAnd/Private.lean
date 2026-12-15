module
public import LogRank.MixedAnd.Private.Play

/-!
# Evaluating a private sparse polynomial

The input types need not be finite. Alice has only finitely many
active-support patterns. Bob has only finitely many Boolean
responses to those patterns, even with arbitrary real coefficients.
A finite set of representatives therefore suffices.
-/
@[expose] public section
noncomputable section
namespace LogRank.MixedAnd
open Finset MixedSampling
open scoped Classical

variable {I X Y : Type} [DecidableEq I]

/-- A private real polynomial with at most q values below each
allowed input, followed by any private Boolean decoding. -/
theorem private_range
    (S : Finset (Finset I)) (P : X → Finset I) (c : Y → Finset I → ℝ)
    (b : Y → ℝ) (decode : Y → ℝ → Bool) (q : ℕ) (hq : 1 ≤ q)
    (h : ∀ x y, ∃ R : Finset ℝ, R.card ≤ q ∧ ∀ Z ⊆ P x, value S (c y) (b y) Z ∈ R) :
    Protocol (fun x y => decode y (value S (c y) (b y) (P x)))
      (2000 * q^4 * (Nat.clog 2 (2 + S.card))^6) := by
  let A (x : X) : S.powerset :=
    ⟨S.filter (· ⊆ P x),mem_powerset.mpr (filter_subset ..)⟩
  let B (y : Y) (L : S.powerset) := decode y (b y + ∑ s ∈ L.val, c y s)
  let _ : Fintype (Set.range A) := Fintype.ofFinite _
  let _ : Fintype (Set.range B) := Fintype.ofFinite _
  let U := univ.image (fun x : Set.range A => x.property.choose)
  let V := univ.image (fun y : Set.range B => y.property.choose)
  let u (x : X) := (Set.rangeFactorization A x).property.choose
  let v (y : Y) := (Set.rangeFactorization B y).property.choose
  have hu (x : X) : u x ∈ U := mem_image_of_mem _ (mem_univ (Set.rangeFactorization A x))
  have hv (y : Y) : v y ∈ V := mem_image_of_mem _ (mem_univ (Set.rangeFactorization B y))
  have ha (x : X) : A (u x) = A x := (Set.rangeFactorization A x).property.choose_spec
  have hb (y : Y) : B (v y) = B y := (Set.rangeFactorization B y).property.choose_spec
  let f (x : X) (y : Y) := B y (A x)
  let N : Private.State q P f :=
    { U := U
      V := V
      S := S
      c := c
      b := b
      decode := decode
      bounded := fun x _ y _ => h x y
      out := fun _ _ _ _ => rfl }
  let d := Nat.clog 2 (2 + S.card)
  have hd : 1 ≤ d := Nat.clog_pos (by decide) (by omega)
  have hs : N.S.card < 2^d := lt_of_lt_of_le
    (show S.card < 2 + S.card by omega) (Nat.le_pow_clog (by decide) _)
  obtain ⟨g,hg,he⟩ := N.play d le_rfl hs
  have heq : f = fun x y => g (u x) (v y) := by
    funext x y
    rw [he _ (hu x) _ (hv y)]
    unfold f
    rw [ha,hb]
  change Protocol f _
  rw [heq]
  exact (hg.precomp u v).mono (Private.cost hd hq)

/-- Booleanity on the downward closure of the allowed Alice inputs
suffices. The cost is independent of the coordinate count and of the
number of different coefficient vectors available to Bob. -/
theorem private_and
    (S : Finset (Finset I)) (P : X → Finset I) (c : Y → Finset I → ℝ)
    (b : Y → ℝ) (f : X → Y → Bool)
    (h : ∀ x y, ∀ Z ⊆ P x, value S (c y) (b y) Z = 0 ∨ value S (c y) (b y) Z = 1)
    (he : ∀ x y, (if f x y then (1:ℝ) else 0) = value S (c y) (b y) (P x)) :
    Protocol f (32000 * (Nat.clog 2 (2 + S.card))^6) := by
  have hr (x : X) (y : Y) : ∃ R : Finset ℝ, R.card ≤ 2 ∧
      ∀ Z ⊆ P x, value S (c y) (b y) Z ∈ R :=
    ⟨{0,1},by simp,fun Z hz => by simpa using h x y Z hz⟩
  let decode (_ : Y) (a : ℝ) := decide (a = 1)
  have hp := private_range S P c b decode 2 (by decide) hr
  have heq : (fun x y => decode y (value S (c y) (b y) (P x))) = f := by
    funext x y
    dsimp only [decode]
    rw [← he]
    cases f x y <;> norm_num
  rw [heq] at hp
  exact hp

end LogRank.MixedAnd
