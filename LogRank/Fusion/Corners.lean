module

public import LogRank.Fusion.Basic

/-! Join independent witnesses by exchanging disjoint sets of coordinates.
The elementary four-cycle inequality bounds the mass on which the joined
visible tuple and both original tuples lie in the same event. -/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.Fusion

open Parent

section Moments

variable {A B : Type} [Fintype A] [Fintype B] {p : A → ℝ} {q : B → ℝ}

lemma sq_avg_le (hp : IsLaw p) (f : A → ℝ) :
    avg p f ^ 2 ≤ avg p (fun x => f x ^ 2) := by
  have h := avg_mono hp (show ∀ x, (2 * avg p f) * f x ≤ f x ^ 2 + avg p f ^ 2 from
    fun x => by nlinarith only [sq_nonneg (f x - avg p f)])
  rw [avg_smul, avg_add, avg_const hp] at h
  linarith

lemma avg_mul_avg (p : A → ℝ) (q : B → ℝ) (f : A → ℝ) (g : B → ℝ) :
    avg p f * avg q g = avg p (fun x => avg q (fun y => f x * g y)) := by
  simp only [avg_smul, avg_mul]

lemma four_cycle (hp : IsLaw p) (hq : IsLaw q) (f : A → B → ℝ) :
    avg p (fun a => avg q (f a)) ^ 4 ≤
      avg p (fun a => avg q (fun b => avg p (fun c => avg q (fun d =>
        f a b * f c b * (f a d * f c d))))) := by
  let F := fun a c => avg q (fun b => f a b * f c b)
  have h : avg p (fun a => avg q (f a)) ^ 2 ≤ avg p (fun a => avg p (F a)) := by
    rw [avg_comm p q f]
    calc
      _ ≤ avg q (fun b => avg p (fun a => f a b) ^ 2) := sq_avg_le hq _
      _ = avg q (fun b => avg p (fun a => avg p (fun c => f a b * f c b))) := by
        simp only [sq, avg_mul_avg]
      _ = _ := by
        rw [avg_comm]
        apply avg_ext
        intro a
        exact avg_comm q p (fun b c => f a b * f c b)
  calc
    _ = (avg p (fun a => avg q (f a)) ^ 2) ^ 2 := by ring
    _ ≤ avg p (fun a => avg p (F a)) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) h 2
    _ ≤ avg p (fun a => avg p (F a) ^ 2) := sq_avg_le hp _
    _ ≤ avg p (fun a => avg p (fun c => F a c ^ 2)) :=
      avg_mono hp fun a => sq_avg_le hp (F a)
    _ = _ := by
      apply avg_ext
      intro a
      rw [avg_comm q p]
      simp only [F, sq, avg_mul_avg]

end Moments

variable {A I : Type} [DecidableEq I]

/-- Take the coordinates in `J` from `x` and the others from `y`. -/
def blend (J : Finset I) (x y : I → A) : I → A := fun i => if i ∈ J then x i else y i

@[simp] lemma blend_twice (J : Finset I) (a b c d : I → A) :
    blend J (blend J a b) (blend J c d) = blend J a d := by
  funext i
  by_cases h : i ∈ J <;> simp [blend, h]

lemma blend_preserves_left {J : Finset I} {g : (I → A) → A} (h : Uses J g)
    (x y : I → A) : g (blend J x y) = g x :=
  h _ _ (fun _ hi => ite_eq_left hi)

lemma blend_preserves_right {J K : Finset I} {g : (I → A) → A} (h : Uses K g)
    (hd : Disjoint J K) (x y : I → A) : g (blend J x y) = g y :=
  h _ _ (fun _ hi => ite_eq_right (disjoint_left.mp hd.symm hi))

variable [Fintype I]

lemma sum_blend [AddCommGroup A] (J : Finset I) (x y : I → A) :
    (∑ i, blend J x y i) + (∑ i, blend J y x i) = (∑ i, x i) + ∑ i, y i := by
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : i ∈ J <;> simp [blend, h, add_comm]

lemma iid_blend (p : A → ℝ) (J : Finset I) (x y : I → A) :
    iid p (blend J x y) * iid p (blend J y x) = iid p x * iid p y := by
  unfold iid
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases h : i ∈ J <;> simp [blend, h, mul_comm]

variable [Fintype A] {p : A → ℝ}

lemma avg_blend_pair (p : A → ℝ) (J : Finset I) (F : (I → A) → (I → A) → ℝ) :
    avg (iid p) (fun z => avg (iid p) (fun w => F (blend J z w) (blend J w z))) =
      avg (iid p) (fun x => avg (iid p) (F x)) := by
  let e : (I → A) × (I → A) ≃ (I → A) × (I → A) :=
    Function.Involutive.toPerm
      (fun a => (blend J a.1 a.2, blend J a.2 a.1)) (by
        rintro ⟨x, y⟩
        simp only [blend_twice, Prod.mk.injEq]
        constructor <;> funext i <;> simp [blend])
  rw [← avg_pair, ← avg_pair]
  exact avg_equiv e _ (fun a => F a.1 a.2) (fun a => iid_blend p J a.1 a.2)

lemma avg_blend (hp : IsLaw p) (J : Finset I) (F : (I → A) → ℝ) :
    avg (iid p) (fun x => avg (iid p) (fun y => F (blend J x y))) =
      avg (iid p) F := by
  rw [avg_blend_pair p J (fun z _ => F z)]
  simp only [avg_const (law_iid hp)]

/-- If a set of input tuples has mass `c`, two independent tuples and
the two crossed tuples all belong to it with probability at least `c⁴`.
Dropping one of those requirements gives the inequality used here. -/
lemma corners (hp : IsLaw p) (E : (I → A) → Prop) (J : Finset I) :
    mass p E ^ 4 ≤ avg (iid p) (fun z => avg (iid p) (fun w =>
      mark (E z ∧ E (blend J z w) ∧ E (blend J w z)))) := by
  let q := iid (I := I) p
  have hq : IsLaw q := law_iid hp
  let f := fun a b => mark (E (blend J a b))
  let G := fun z w => mark (E z ∧ E (blend J z w) ∧ E (blend J w z))
  have h : avg q (fun a => avg q (f a)) = mass p E := by
    rw [mass_avg]
    exact avg_blend hp J (fun x => mark (E x))
  rw [← h]
  refine (four_cycle hq hq f).trans ?_
  calc
    _ ≤ avg q (fun a => avg q (fun b => avg q (fun c => avg q (fun d =>
        G (blend J a b) (blend J c d))))) := by
      apply avg₂_mono hq hq
      intro a b
      apply avg₂_mono hq hq
      intro c d
      simp only [f, G, blend_twice, ← mark_and]
      exact mark_mono (fun h => ⟨h.1.1, h.2.1, h.1.2⟩)
    _ = _ := by
      simp only [q, avg_blend hp J (G _)]
      exact avg_blend hp J (fun z => avg q (G z))

end LogRank.Fusion
