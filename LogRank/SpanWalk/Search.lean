module
public import LogRank.SpanWalk.Retain
public import LogRank.SpanWalk.Sparse

/-! Finding a successful test with all earlier tests excluded. -/
@[expose] public section
noncomputable section
namespace LogRank.SpanWalk
open Finset Ordered TwoThirds
open scoped Classical

variable {X Y Z I E : Type} {S A U : Finset X} {T B V : Finset Y}
  {a b c d k l m n p q r t D : ℕ}


def Occurs (P : I → X → Y → Prop) (J : Finset I) (x : X) (y : Y) :=
  ∃ i ∈ J, P i x y

def Before (P : I → X → Y → Prop) (key : I → ℕ) (J : Finset I) (i : I)
    (S : Finset X) (T : Finset Y) : Prop :=
  ∀ j ∈ J, key j < key i → ∀ x ∈ S, ∀ y ∈ T, ¬ P j x y

def searchCost (b p n : ℕ) := 7*(b+(p+5)*n)*(n+1)

variable {P : I → X → Y → Prop} {key : I → ℕ} {J L : Finset I}

lemma search_next (b p n : ℕ) :
    7*(b+3) + searchCost (b+p+5) p n ≤ searchCost b p (n+1) := by
  unfold searchCost
  linarith only [Nat.zero_le p,Nat.zero_le n,Nat.zero_le (p*n)]

lemma Before.restrict {i : I} (h : Before P key J i S T) (hu : U ⊆ S) (hv : V ⊆ T) :
    Before P key J i U V :=
  fun j hj he x hx y hy => h j hj he x (hu hx) y (hv hy)

lemma Before.early {i : I} (h : Before P key L i S T) (hi : i ∈ L)
    (hl : ∀ i ∈ L, ∀ j ∈ J \ L, key i ≤ key j) :
    Before P key J i S T := by
  intro j hj he
  have h' : j ∈ L := by
    by_contra hn
    exact he.not_ge (hl i hi j (mem_sdiff.mpr ⟨hj,hn⟩))
  exact h j h' he

lemma Before.late {i : I} (h : Before P key (J \ L) i S T)
    (hq : ∀ x ∈ S, ∀ y ∈ T, ¬ Occurs P L x y) :
    Before P key J i S T := by
  intro j hj he x hx y hy hp
  by_cases h' : j ∈ L
  · exact hq x hx y hy ⟨j,h',hp⟩
  exact h j (mem_sdiff.mpr ⟨hj,h'⟩) he x hx y hy hp

lemma large_mass (h : Large S T U V a) (hp : U.card*V.card ≤ 2^b*r) :
    S.card*T.card ≤ 2^(a+b)*r :=
  le_trans h (by rw [pow_add,mul_assoc]; exact Nat.mul_le_mul_left _ hp)

lemma large_pos (h : Large S T U V a) (hp : 0 < S.card*T.card) :
    0 < U.card*V.card :=
  Nat.pos_of_mul_pos_left (hp.trans_le h)

theorem seek (h : J.card ≤ 2^n) (hd : ∀ L ⊆ J, Detected (Occurs P L) (2^p))
    (hp : 0 < S.card*T.card) (he : S.card*T.card ≤ 2^b*mass S T (Occurs P J))
    (key : I → ℕ) :
    ∃ i ∈ J, ∃ U ⊆ S, ∃ V ⊆ T, S.card*T.card ≤ 2^(searchCost b p n)*mass U V (P i) ∧
      Before P key J i U V := by
  induction n generalizing S T J b with
  | zero =>
    have hJ : J.Nonempty := by
      by_contra hn
      rw [not_nonempty_iff_eq_empty.mp hn] at he
      have hh : mass S T (Occurs P ∅) = 0 := by simp [mass, Occurs]
      rw [hh,mul_zero] at he
      omega
    obtain ⟨i,hi⟩ := hJ
    rw [pow_zero] at h
    have heq : J = {i} := eq_of_subset_of_card_le (singleton_subset_iff.mpr hi)
      (by simpa using h) |>.symm
    subst J
    refine ⟨i,mem_singleton_self _,S,Subset.rfl,T,Subset.rfl,?_,?_⟩
    · rw [show Occurs P {i} = P i by funext x y; simp [Occurs]] at he
      refine he.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ?_))
      unfold searchCost
      omega
    · intro j hj
      rw [mem_singleton.mp hj]
      exact fun hlt => False.elim (lt_irrefl _ hlt)
  | succ n ih =>
    obtain ⟨L,hL,hl,hr,ho⟩ := half J key h
    have cost := search_next b p n
    by_cases h' : S.card*T.card ≤ 2^(b+p+5)*mass S T (Occurs P L)
    · obtain ⟨i,hi,U,hu,V,hv,hh,hb⟩ :=
        ih hl (fun M hm => hd M (hm.trans hL)) hp h'
      exact ⟨i,hL hi,U,hu,V,hv,hh.trans (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by decide) (by omega))),hb.early hi ho⟩
    obtain ⟨A,hA,B,hB,hg,hm,hq⟩ := retain (hd L hL) (lt_of_not_ge h') he
    have he' : A.card*B.card ≤ 2^(b+p+5)*mass A B (Occurs P (J \ L)) := by
      refine hm.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) ?_)
      apply mass_mono
      rintro x hx y hy ⟨i,hi,hx'⟩
      exact ⟨i,mem_sdiff.mpr ⟨hi,fun hi' => hq x hx y hy ⟨i,hi',hx'⟩⟩,hx'⟩
    obtain ⟨i,hi,U,hu,V,hv,hh,hb⟩ := ih hr
      (fun M hM => hd M (hM.trans sdiff_subset)) (large_pos hg hp) he'
    exact ⟨i,sdiff_subset hi,U,hu.trans hA,V,hv.trans hB,
      (large_mass hg hh).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) cost)),
      hb.late (fun x hx y hy => hq x (hu hx) y (hv hy))⟩

end LogRank.SpanWalk
