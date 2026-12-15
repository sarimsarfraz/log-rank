module
public import LogRank.Flat.Spec
public import LogRank.Flat.Signs

/-!
# Integer geometry of nested interiors

All operators below use positive unit steps. Connectivity is proved
by induction on the sum of coordinates above the lower corner.
-/
@[expose] public section
noncomputable section
namespace LogRank.Flat
open Finset
open scoped Classical

variable {ι : Type} {n : ι → ℕ} {t s : ℕ}

def unit (i : ι) : ι → ℤ := Pi.single i 1

lemma unit_apply (i j : ι) : unit i j = if j = i then 1 else 0 := Pi.single_apply _ _ _

lemma bounded_unit (i : ι) : bounded (unit i) 1 := by
  intro j
  rw [unit_apply]
  split <;> norm_num

lemma bounded_neg_unit (i : ι) : bounded (-unit i) 1 := by
  intro j
  rw [Pi.neg_apply,unit_apply]
  split <;> norm_num

lemma inside.mono {x : Box n} (h : inside t x) (hle : s ≤ t) : inside s x :=
  fun i => by have := h i; omega

abbrev Frame (n : ι → ℕ) (t : ℕ) := {x : Box n // inside t x}

namespace Frame

def p (x : Frame n t) := point x.val

lemma p_bounds (x : Frame n t) (i : ι) :
    (t:ℤ) ≤ x.p i ∧ x.p i + t < n i := by
  have := x.property i
  simp only [p,point]
  omega

lemma ext {x y : Frame n t} (h : x.p = y.p) : x = y := by
  apply Subtype.ext
  funext i
  apply Fin.ext
  exact Int.ofNat_inj.mp (congrFun h i)

lemma exists_p (z : ι → ℤ) (h : ∀ i, (t:ℤ) ≤ z i ∧ z i + t < n i) :
    ∃ x : Frame n t, x.p = z := by
  let x : Box n := fun i => ⟨(z i).toNat,by have := h i; omega⟩
  have hx : inside t x := by
    intro i
    simp only [x]
    have := h i
    omega
  exact ⟨⟨x,hx⟩,funext fun i => Int.toNat_of_nonneg (by have := h i; omega)⟩

def embed (ht : s ≤ t) (x : Frame n t) : Frame n s := ⟨x.val,x.property.mono ht⟩

lemma embed_p (ht : s ≤ t) (x : Frame n t) : (embed ht x).p = x.p := rfl

def here (x : Frame n (t+1)) : Frame n t := embed (Nat.le_succ _) x

lemma here_p (x : Frame n (t+1)) : x.here.p = x.p := rfl

lemma exists_move (x : Frame n (t+1)) {z : ι → ℤ} (hz : bounded z 1) :
    ∃ y : Frame n t, y.p = x.p + z := by
  apply exists_p
  intro i
  rw [Pi.add_apply]
  have := hz i
  have := x.p_bounds i
  omega

def up (i : ι) (x : Frame n (t+1)) : Frame n t :=
  (exists_move x (bounded_unit i)).choose

def down (i : ι) (x : Frame n (t+1)) : Frame n t :=
  (exists_move x (bounded_neg_unit i)).choose

lemma up_p (i : ι) (x : Frame n (t+1)) : (up i x).p = x.p + unit i :=
  (exists_move x (bounded_unit i)).choose_spec

lemma down_p (i : ι) (x : Frame n (t+1)) : (down i x).p = x.p + -unit i :=
  (exists_move x (bounded_neg_unit i)).choose_spec

lemma up_here {x y : Frame n (t+1)} (i : ι) (h : y.p = x.p + unit i) :
    up i x = y.here :=
  ext ((up_p i x).trans h.symm)

lemma up_down (i : ι) (x : Frame n (t+2)) :
    up i (down i x) = x.here.here := by
  apply ext
  rw [up_p,down_p,here_p,here_p,neg_add_cancel_right]

lemma here_up (i : ι) (x : Frame n (t+2)) :
    (up i x).here = up i x.here := by
  apply ext
  rw [here_p,up_p,up_p,here_p]

lemma up_up (i j : ι) (x : Frame n (t+2)) : up i (up j x) = up j (up i x) := by
  apply ext
  rw [up_p,up_p,up_p,up_p,add_right_comm]

lemma corner (h : ∀ i, 2*t < n i) : ∃ x : Frame n t, ∀ i, x.p i = t := by
  obtain ⟨x,hx⟩ := exists_p (n := n) (t := t) (fun _ => (t:ℤ))
    (fun i => by have := h i; omega)
  exact ⟨x,fun i => congrFun hx i⟩

lemma from_corner [Fintype ι] {x : Frame n t} (hx : ∀ i, x.p i = t)
    (P : Frame n t → Prop) (h0 : P x)
    (hs : ∀ y z : Frame n t, ∀ i, z.p = y.p + unit i → P y → P z) (y : Frame n t) : P y := by
  generalize he : (∑ i, (y.val i).val) = k
  induction k using Nat.strong_induction_on generalizing y with
  | ind k ih =>
    by_cases ha : ∃ i, (t:ℤ) < y.p i
    · obtain ⟨i,hi⟩ := ha
      obtain ⟨z,hz⟩ := exists_p (n := n) (t := t) (y.p - unit i) (by
        intro j
        rw [Pi.sub_apply,unit_apply]
        have := y.p_bounds j
        split
        · subst j
          omega
        · omega)
      apply hs z y i (by rw [hz,sub_add_cancel])
      apply ih _ _ z rfl
      rw [← he]
      apply sum_lt_sum
      · intro j _
        have h := congrFun hz j
        simp only [Pi.sub_apply,unit_apply,p,point] at h
        split at h <;> omega
      · refine ⟨i,mem_univ _,?_⟩
        have h := congrFun hz i
        simp only [Pi.sub_apply,unit_apply,ite_true,p,point] at h
        omega
    push Not at ha
    have heq : y = x := by
      apply ext
      funext i
      rw [hx]
      exact le_antisymm (ha i) (y.p_bounds i).1
    rwa [heq]

end Frame
end LogRank.Flat
