module
public import LogRank.ShortMoves.Peel
public import LogRank.ShortMoves.Score

/-! Remove sparse errors using a row basis of the difference from the favored value. -/
@[expose] public section
noncomputable section
namespace LogRank.ShortMoves
open Finset
open scoped Classical Pointwise


open Matrix Real Fractional

variable {X Y : Type} {R : ℕ} {P : Finset X} {Q : Finset Y}

def errors (M : X → Y → ℝ) (a : ℝ) (Q : Finset Y) (x : X) :=
  Q.filter fun y => M x y ≠ a

lemma count_errors (M : X → Y → ℝ) (a : ℝ)
    (h : 0 ≤ ∑ z ∈ P ×ˢ Q, score (Function.uncurry M) a R z) :
    4*(R+1) * (∑ x ∈ P, (errors M a Q x).card) ≤ P.card * Q.card := by
  have he : ∑ z ∈ P ×ˢ Q, score (Function.uncurry M) a R z =
      (P.card:ℝ)*Q.card - penalty R * (∑ x ∈ P, ((errors M a Q x).card:ℝ)) := by
    rw [sum_product]
    have hh (x : X) : (∑ y ∈ Q, score (Function.uncurry M) a R (x,y)) =
        (Q.card:ℝ) - penalty R * ((errors M a Q x).card:ℝ) := by
      simp only [score,sum_sub_distrib,← sum_filter,sum_const,
        nsmul_eq_mul,mul_one,errors,mul_comm]
      rfl
    simp_rw [hh]
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  rw [he,penalty] at h
  have hh := sub_nonneg.mp h
  have hx : 8*(R+1)*(∑ x ∈ P, (errors M a Q x).card) ≤ P.card*Q.card := by
    exact_mod_cast hh
  exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))) hx

lemma trim (b : X → ℕ) {s : ℕ} (hs : 0 < s)
    (h : 4*(R+1)*(∑ x ∈ P, b x) ≤ P.card*s) :
    ∃ U ⊆ P, P.card ≤ 2*U.card ∧ ∀ x ∈ U, 2*(R+1)*b x ≤ s := by
  let U := P.filter fun x => 2*(R+1)*b x ≤ s
  have hu : U ⊆ P := filter_subset _ _
  refine ⟨U,hu,?_,fun x hx => (mem_filter.mp hx).2⟩
  have he : (P \ U).card * s ≤ 2*(R+1)*(∑ x ∈ P, b x) := by
    rw [← smul_eq_mul,← sum_const,mul_sum]
    refine (sum_le_sum (g := fun x => 2*(R+1)*b x) (fun x hx => ?_)).trans
      (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.zero_le _))
    obtain ⟨hx,hh⟩ := mem_sdiff.mp hx
    exact le_of_not_ge (fun h => hh (mem_filter.mpr ⟨hx,h⟩))
  have hc : 2*(P \ U).card ≤ P.card := by
    apply le_of_mul_le_mul_right _ hs
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left 2 he).trans (by ring_nf at h ⊢; exact h)
  rw [card_sdiff_of_subset hu] at hc
  omega

lemma avoid (b : X → Finset Y) {J : Finset X}
    (hj : J.card ≤ R+1) (hb : ∀ x ∈ J, 2*(R+1)*(b x).card ≤ Q.card) :
    Q.card ≤ 2*(Q \ J.biUnion b).card := by
  have he : (R+1)*(2*(J.biUnion b).card) ≤ (R+1)*Q.card := by
    rw [← mul_assoc,mul_comm (R+1)]
    calc
      _ ≤ 2*(R+1)*∑ x ∈ J, (b x).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ ≤ ∑ _ ∈ J, Q.card := by rw [mul_sum];exact sum_le_sum hb
      _ ≤ _ := by rw [sum_const,smul_eq_mul];exact Nat.mul_le_mul_right _ hj
  have hx := Nat.le_of_mul_le_mul_left he (Nat.succ_pos R)
  have hd := card_le_card_sdiff_add_card (s := Q) (t := J.biUnion b)
  omega

variable [Fintype X] [Fintype Y]

lemma clean (M : X → Y → ℝ) (a : ℝ) (hr : (Matrix.of M).rank ≤ R)
    (hq : 0 < Q.card)
    (h : 0 ≤ ∑ z ∈ P ×ˢ Q, score (Function.uncurry M) a R z) :
    ∃ U ⊆ P, ∃ W ⊆ Q, P.card ≤ 2*U.card ∧ Q.card ≤ 2*W.card ∧
      ∀ x ∈ U, ∀ y ∈ W, M x y = a := by
  let b := errors M a Q
  obtain ⟨U,hu,hU,hb⟩ := trim (fun x => (b x).card) hq (count_errors M a h)
  let D := Matrix.of fun x y => M x y + (-a)
  obtain ⟨J,hj,he,hs⟩ := basis_exists D U Q
  have hi : J.card ≤ R+1 := by
    rw [he]
    refine (rankOn_mono D (subset_univ _) (subset_univ _)).trans ?_
    rw [rankOn_univ]
    exact (((TwoThirds.Factors.full M).add (TwoThirds.Factors.const (-a))).rank_le).trans
      (Nat.add_le_add_right hr 1)
  refine ⟨U,hu,Q \ J.biUnion b,sdiff_subset,hU,avoid b hi (fun x hx => hb _ (hj hx)),?_⟩
  intro x hx y hy
  obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
  obtain ⟨c,hc⟩ := hs x hx
  have hh : D x y = 0 := by
    rw [hc y hy]
    refine sum_eq_zero fun i hii => ?_
    have hm : M i y = a := by
      by_contra hz
      exact hn (mem_biUnion.mpr ⟨i,hii,mem_filter.mpr ⟨hy,hz⟩⟩)
    simp [D,hm]
  exact sub_eq_zero.mp hh

lemma trimmed_size {t a b p q u : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hp : 0 ≤ p)
    (he : exp (-t) * (a*b) ≤ p*q) (hq : q ≤ b) (hu : p ≤ 2*u) :
    exp (-(t+1))*a ≤ u := by
  have hh := mul_le_mul_of_nonneg_right
    (Factors.twice_exp (show -(t+1)+1 ≤ -t by linarith)) ha
  have hx := le_of_mul_le_mul_right (show exp (-t) * a * b ≤ p*b by
    rw [mul_assoc]
    exact he.trans (mul_le_mul_of_nonneg_left hq hp)) hb
  linarith only [hh,hx,hu]

theorem boxes {ι : Type} [Fintype ι] {S : Finset ℝ} {G : ℝ}
    (M : X → Y → ℝ) (u : X → ι → ℝ) (v : Y → ι → ℝ)
    (hh : ∀ x y, M x y ∈ S)
    (hs : ∀ a ∈ S, ∀ b ∈ S, a < b → a+1 ≤ b)
    (hg : 0 ≤ G) (hu : ∀ x, u x ⬝ᵥ u x ≤ G) (hv : ∀ y, v y ⬝ᵥ v y ≤ G)
    (hm : ∀ x y, M x y = u x ⬝ᵥ v y) (hr : (Matrix.of M).rank ≤ R) :
    Boxes M (cost R S.card G + 1) := by
  intro A B ha hb
  obtain ⟨a,_,P,hP,Q,hQ,h⟩ := rectangle M u v hh hs hg hu hv hm R ha hb
  have ha' : 0 < (A.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ha)
  have hb' : 0 < (B.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hb)
  rw [card_product,Nat.cast_mul] at h
  have hi := lt_of_lt_of_le (by positivity) h
  have ht := h.trans (score_le _ _ _ _)
  rw [card_product,Nat.cast_mul] at ht
  have hq : 0 < Q.card := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,Nat.cast_zero,mul_zero] at ht
    exact (not_le_of_gt (by positivity)) ht
  obtain ⟨U,hu,W,hw,h₁,h₂,hflat⟩ := clean M a hr hq hi.le
  refine ⟨U,hu.trans hP,W,hw.trans hQ,?_,?_,a,hflat⟩
  · exact trimmed_size ha'.le hb' (by positivity) ht
      (Nat.cast_le.mpr (card_le_card hQ)) (by exact_mod_cast h₁)
  rw [mul_comm (A.card:ℝ),mul_comm (P.card:ℝ)] at ht
  exact trimmed_size hb'.le ha' (by positivity) ht
    (Nat.cast_le.mpr (card_le_card hP)) (by exact_mod_cast h₂)

end LogRank.ShortMoves
