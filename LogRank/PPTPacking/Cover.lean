module
public import LogRank.PPTPacking.Local

/-!
# Projector packing by repeated half-diameter covers
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Packing
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {I X : Type} [Fintype I] {u : X → I → ℝ} {γ δ R : ℝ}

/-- The witness can depend on both the subset and the scale. Only almost
equidistant sets of projectors need a single test. -/
def LocalSecants (u : X → I → ℝ) (γ : ℝ) :=
  ∀ (P : Finset X) (R : ℝ), 0 < R →
    (∀ x ∈ P, ∀ y ∈ P, gap (u x) (u y) ≤ R^2) →
    (∀ x ∈ P, ∀ y ∈ P, x ≠ y → R^2/16 ≤ gap (u x) (u y)) →
    Secants (fun x : ↥P => u x.val) γ

lemma Secants.local {u : X → I → ℝ} (hs : Secants u γ) : LocalSecants u γ := by
  obtain ⟨T,ht,hg⟩ := hs
  exact fun _ _ _ _ _ => ⟨T,ht,fun x y => hg x.val y.val⟩

lemma nets (u : X → I → ℝ) (S : Finset X) (t : ℝ) (ht : 0 ≤ t)
    (hu : ∀ x, UnitVec (u x)) :
    ∃ P ⊆ S, (∀ x ∈ P, ∀ y ∈ P, x ≠ y → t ≤ gap (u x) (u y)) ∧
      ∀ x ∈ S, ∃ y ∈ P, gap (u x) (u y) ≤ t := by
  let A : Finset (Finset X) :=
    S.powerset.filter fun P => ∀ x ∈ P, ∀ y ∈ P, x ≠ y → t ≤ gap (u x) (u y)
  have he : (∅ : Finset X) ∈ A := by simp [A]
  obtain ⟨P,hP,hmax⟩ := exists_max_image A card ⟨_,he⟩
  obtain ⟨hs,hsep⟩ := mem_filter.mp hP
  refine ⟨P,mem_powerset.mp hs,hsep,fun x hx => ?_⟩
  by_contra! hc
  have hn : x ∉ P := fun h => (hc x h).not_ge ((hu x).gap_self.trans_le ht)
  have hi : insert x P ∈ A := by
    refine mem_filter.mpr ⟨mem_powerset.mpr
      (insert_subset hx (mem_powerset.mp hs)),fun a ha b hb hab => ?_⟩
    rcases mem_insert.mp ha with rfl|hia <;> rcases mem_insert.mp hb with rfl|hib
    · exact (hab rfl).elim
    · exact (hc _ hib).le
    · exact (hc _ hia).le.trans_eq (gap_comm _ _)
    · exact hsep a hia b hib hab
  exact (card_lt_card (ssubset_insert hn)).not_ge (hmax _ hi)

lemma exp_of_log_card {n : ℕ} {v : ℝ} (h : log n ≤ v) : (n:ℝ) ≤ exp v := by
  by_cases hn : n = 0
  · rw [hn,Nat.cast_zero]
    exact (exp_pos _).le
  exact (exp_log (by positivity : 0 < (n:ℝ))).symm.trans_le (exp_le_exp.mpr h)

/-- A local secant test bounds the packing number down to every positive resolution. -/
theorem covering (hp : ProductBound) (hγ : 0 < γ)
    (hu : ∀ x, UnitVec (u x)) (hs : LocalSecants u γ)
    (hd : ∀ x y, x ≠ y → δ ≤ gap (u x) (u y)) (n : ℕ)
    (S : Finset X) (hR : 0 < R)
    (hb : ∀ x ∈ S, ∀ y ∈ S, gap (u x) (u y) ≤ R^2) (hn : R^2 < 4^n * δ) :
    (S.card : ℝ) ≤ exp (n * localCost I γ) := by
  induction n generalizing S R with
  | zero =>
    rw [pow_zero,one_mul] at hn
    rw [Nat.cast_zero,zero_mul,exp_zero]
    exact Nat.cast_le_one.mpr (card_le_one.mpr fun x hx y hy =>
      by_contra fun h => hn.not_ge ((hd x y h).trans (hb x hx y hy)))
  | succ n ih =>
    by_cases he : S.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero]
      exact (exp_pos _).le
    obtain ⟨P,hP,hsep,hcov⟩ := nets u S (R^2/16) (by positivity) hu
    let C (y : X) := S.filter fun x => gap (u x) (u y) ≤ R^2/16
    have hi : S ⊆ P.biUnion C := by
      intro x hx
      obtain ⟨y,hy,hy'⟩ := hcov x hx
      exact mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨hx,hy'⟩⟩
    have hP' : (P.card:ℝ) ≤ exp (localCost I γ) := by
      obtain ⟨a,ha⟩ := he
      have hp' (x) (hx : x ∈ P) (y) (hy : y ∈ P) := hb x (hP hx) y (hP hy)
      have ht := local_bound hp hγ (fun x : ↥P => hu x.val) (hu a)
        (hs P R hR hp' hsep) hR (fun x => hb _ (hP x.property) a ha)
        (fun x y h => hsep _ x.property _ y.property (fun e => h (Subtype.ext e)))
      rw [Fintype.card_coe] at ht
      exact exp_of_log_card ht
    have hC (y : X) : ((C y).card:ℝ) ≤ exp (n * localCost I γ) := by
      apply ih (C y) (R:=R/2) (by positivity)
      · intro a ha b hb'
        have ha' := (mem_filter.mp ha).2
        have hb'' := (mem_filter.mp hb').2
        linarith only [ha',hb'',gap_triangle (hu a) (hu b) (hu y)]
      rw [pow_succ 4] at hn
      linarith only [hn]
    calc
      _ ≤ ((∑ y ∈ P, (C y).card : ℕ):ℝ) :=
        Nat.cast_le.mpr ((card_le_card hi).trans card_biUnion_le)
      _ ≤ ∑ _y ∈ P, exp (n * localCost I γ) := by
        rw [Nat.cast_sum]
        exact sum_le_sum fun y _ => hC y
      _ ≤ exp (localCost I γ) * exp (n * localCost I γ) := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hP' (exp_pos _).le
      _ = _ := by rw [← exp_add,Nat.cast_succ,add_mul,one_mul,add_comm]

end LogRank.PPT.Packing
