module
public import LogRank.MixedAnd.PrivateDegree.Hitting
public import LogRank.MixedAnd.PrivateDegree.Near
public import LogRank.Ordered.Partition

/-!
# Disagreements with a public baseline

Every disagreement has a witness among the positive leaves of a
comparison protocol. Keeping the signed difference as a real-valued test
preserves the joint span of the original slices.
-/

@[expose] public section
noncomputable section
namespace LogRank.PrivateDegree
open Finset Fractional MixedAnd
open scoped Classical

variable {X Y A I : Type} {f g : X → Y → Bool} {n : ℕ}

lemma finish_on [Fintype X] [Fintype Y] (h : On f univ univ n) : Protocol f n := by
  obtain ⟨g,hg,he⟩ := h
  rw [show f = g from funext fun x => funext fun y => (he x (mem_univ _) y (mem_univ _)).symm]
  exact hg

private lemma bob (h : Protocol f n) : BobProtocol f n := by
  induction h with
  | leaf v k => exact .leaf (fun _ => v) k
  | alice q F k _ ih => exact .alice q F k ih
  | bob q F k _ ih => exact .bob q F k ih

lemma minus_ne (a b : Bool) : sign a - sign b ≠ 0 ↔ a ≠ b := by
  cases a <;> cases b <;> norm_num [sign]

variable [Fintype X] [Fintype Y]

private lemma compare (hf : Protocol f n) (hg : Protocol g n) :
    Protocol (fun x y => decide (f x y ≠ g x y)) (2*n) := by
  apply finish_on
  rw [two_mul]
  refine (reveals_bit hf).follow fun U _ V _ a ha => ?_
  have h : On (fun x y => decide (f x y ≠ g x y)) U V (0+n) := by
    refine (reveals_bit hg).follow fun u hu v hv b hb =>
      ⟨_,.leaf (decide (a ≠ b)) _,fun x hx y hy => ?_⟩
    simp only [ha x (hu hx) y (hv hy),hb x hx y hy]
  simpa using h

lemma witnesses (hf : Protocol f n) (hg : Protocol g n) :
    ∃ W : Finset (Rect X Y), W.card ≤ 2^(2*n) ∧
      ∀ x y, f x y ≠ g x y →
        ∃ r ∈ W, inside r x y ∧ ∀ x y, inside r x y → f x y ≠ g x y := by
  obtain ⟨m,hm,P,Q,h⟩ := Ordered.partition (compare hf hg)
  let R (i : ℕ) : Rect X Y := (univ.filter (P i ·),univ.filter (Q i ·))
  refine ⟨(range m).image R,card_image_le.trans ((card_range m).le.trans hm),?_⟩
  intro x y hne
  have ht := h x y
  rw [ite_eq_left (decide_eq_true hne)] at ht
  have hh : ∃ i ∈ range m, P i x = true ∧ Q i y = true := by
    by_contra! hn
    have hz : (∑ i ∈ range m, if P i x && Q i y then 1 else 0 : ℕ) = 0 := by
      exact sum_eq_zero fun i hi => ite_eq_right fun h' =>
        hn i hi (Bool.and_eq_true_iff.mp h').1 (Bool.and_eq_true_iff.mp h').2
    omega
  obtain ⟨i,hi,hp,hq⟩ := hh
  refine ⟨R i,mem_image_of_mem _ hi,⟨mem_filter.mpr ⟨mem_univ _,hp⟩,
    mem_filter.mpr ⟨mem_univ _,hq⟩⟩,?_⟩
  intro x y hxy he
  have hs := h x y
  simp only [he,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,ite_false] at hs
  have hz := sum_eq_zero_iff.mp hs i hi
  simp [(mem_filter.mp hxy.1).2,(mem_filter.mp hxy.2).2] at hz

def minus (F : A → X → Y → Bool) (z t : A) (x : X) (y : Y) :=
  sign (F t x y) - sign (F z x y)

variable [Fintype I] [DecidableEq I] {T : I → Type} [∀ i, Fintype (T i)]
  {F : (∀ i, T i) → X → Y → Bool} {z : ∀ i, T i} {R : Finset I}
  {K : Finset (∀ i, T i)} {b u C : ℕ}

def tests (F : (∀ i, T i) → X → Y → Bool) (hK : K ⊆ near z R b) :
    Tests I (∀ i, T i) X Y :=
  ⟨K,change z,minus F z,fun _ ht => (near_spec (hK ht)).1⟩

lemma draw (hF : ∀ z, Protocol (F z) C) (hb : ∀ x y, BS (fun t => F t x y) b)
    (hK : K ⊆ near z R b) (hk : K.card ≤ 2^u) :
    Reveals ((tests F hK).Hit (allowance b b)) univ univ (6*b^2*(u + 2*C + 2)^2) := by
  let D := tests F hK
  choose W hw he using fun t => witnesses (hF t) (hF z)
  have hc : (K.biUnion W).card < 2^(u+2*C+1) := by
    refine lt_of_le_of_lt (card_biUnion_le.trans ?_)
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self (u+2*C)))
    rw [pow_add]
    refine le_trans ?_ (Nat.mul_le_mul_right _ hk)
    rw [← smul_eq_mul,← sum_const]
    exact sum_le_sum fun t _ => hw t
  have hw' : D.Witnesses (K.biUnion W) := by
    intro t ht x y hn
    obtain ⟨r,hr,hi,h⟩ := he t x y ((minus_ne ..).mp hn)
    exact ⟨r,mem_biUnion.mpr ⟨t,ht,hr⟩,hi,fun x y hi => (minus_ne ..).mpr (h x y hi)⟩
  have hr (t) (_ : t ∈ D.K) : (Matrix.of (D.g t)).rank ≤ 2^(2*C) := by
    rw [two_mul]
    exact (((bob (hF t)).pair (bob (hF z))).map
      (fun p _ => sign p.1 - sign p.2)).factors.rank_le
  have hm : D.Matching univ univ b := by
    intro x _ y _ B _ hs ha
    exact (hb x y).disjoint z hs fun t ht => ⟨t,Subset.rfl,(minus_ne ..).mp (ha t ht)⟩
  refine (D.hitting (d := b) (fun _ ht => (near_spec (hK ht)).2.2)
    hk hr hw' hc hm).mono ?_
  rw [pow_two (u+2*C+2),← Nat.mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)

end LogRank.PrivateDegree
