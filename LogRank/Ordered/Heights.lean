module
public import LogRank.Ordered.Induction

/-! The distinct-height test and its translation rule in a real vector space. -/
@[expose] public section
noncomputable section
namespace LogRank.Ordered
open Finset
open scoped Classical

variable {X Y Z W : Type} {S A U : Finset X} {T B V : Finset Y}
  {a b c d k l m n r t : ℕ} {E : Type} [AddCommGroup E] {s : ℕ → X → Y → E}

variable {w : Test E} {D i j u v : ℕ}

def distinct (E : Type) : Test E := fun _ z => Function.Injective z

def heights (s : ℕ → X → Y → E) (l r : ℕ) (x : X) (y : Y) :=
  (Icc l r).image (fun j => s j x y)

omit [AddCommGroup E] in
lemma event_iff {x : X} {y : Y} :
    Event (distinct E) s k l r x y ↔ k ≤ (heights s l r x y).card := by
  constructor
  · rintro ⟨τ,hτ⟩
    let z : Fin k → E := fun i => s (τ i) x y
    have hh : univ.image z ⊆ heights s l r x y := by
      intro a ha
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      exact mem_image.mpr ⟨_,(τ i).property,rfl⟩
    have he := card_le_card hh
    rwa [card_image_of_injective _ (show Function.Injective z from hτ),
      card_univ,Fintype.card_fin] at he
  · intro h
    let H := heights s l r x y
    obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin k) ≤ Fintype.card H by
        rw [Fintype.card_fin,Fintype.card_coe]; exact h)
    have hp (i) : ∃ j ∈ Icc l r, s j x y = (a i).val := mem_image.mp (a i).property
    choose j hj he using hp
    refine ⟨fun i => ⟨j i,hj i⟩,?_⟩
    intro i i' hh
    exact a.injective (Subtype.ext ((he i).symm.trans (hh.trans (he i'))))

omit [AddCommGroup E] in
lemma quiet_iff : Quiet (distinct E) s (k+1) l r S T ↔
    ∀ x ∈ S, ∀ y ∈ T, (heights s l r x y).card ≤ k := by
  simp only [Quiet,event_iff,not_le,Nat.lt_succ_iff]

lemma distinct_shift (k : ℕ) (z : Fin k → E) (a : E) :
    distinct E k (fun i => z i - a) ↔ distinct E k z :=
  ⟨fun h _ _ he => h (congrArg (· - a) he),fun h _ _ he => h (sub_left_injective he)⟩

omit [AddCommGroup E] in
lemma distinct_pair (z : Fin 2 → E) : distinct E 2 z ↔ z 0 ≠ z 1 := by
  constructor
  · exact fun h he => (by decide : (0 : Fin 2) ≠ 1) (h he)
  intro h i j
  fin_cases i <;> fin_cases j <;> simp [h,h.symm]

/-- Summing the witnessed relative positions subtracts k copies of the
anchor from the sum of all the distinct heights in the interval. -/
lemma total (hq : Quiet (distinct E) s (k+1) l r S T)
    (hm : Marker (distinct E) s k l r i S T) :
    Column (fun x y => (∑ z ∈ heights s l r x y, z) - k • s i x y) S T := by
  obtain ⟨_,τ,⟨v,hv⟩,he⟩ := hm
  refine ⟨fun y => ∑ j, v y j,?_⟩
  intro x hx y hy
  let z (j : Fin k) := s (τ j) x y
  have hz : Function.Injective z := (distinct_shift _ z (s i x y)).mp (he x hx y hy)
  have hsub : univ.image z ⊆ heights s l r x y := by
    intro a ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp ha
    exact mem_image.mpr ⟨_,(τ j).property,rfl⟩
  have heq : univ.image z = heights s l r x y := by
    refine eq_of_subset_of_card_le hsub ?_
    rw [card_image_of_injective _ hz,card_univ,Fintype.card_fin]
    exact quiet_iff.mp hq x hx y hy
  change (∑ a ∈ heights s l r x y, a) - k • s i x y = ∑ j, v y j
  rw [← heq,sum_image hz.injOn,← hv x hx y hy]
  simp only [record,delta,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,z]

variable [Module ℝ E]

theorem distinct_align (s : ℕ → X → Y → E) (m d : ℕ) : Alignment (distinct E) s m d := by
  intro k hk _ l r _ _ S T hq i j hi hj
  obtain ⟨a,ha⟩ := total hq hi
  obtain ⟨b,hb⟩ := total hq hj
  refine ⟨fun y => (k:ℝ)⁻¹ • (a y - b y),fun x hx y hy => ?_⟩
  have h₁ := ha x hx y hy
  have h₂ := hb x hx y hy
  dsimp only at h₁ h₂ ⊢
  rw [← h₁,← h₂,sub_sub_sub_cancel_left,← smul_sub,← Nat.cast_smul_eq_nsmul ℝ,
    inv_smul_smul₀ (by exact_mod_cast (show k ≠ 0 by omega) : (k:ℝ) ≠ 0)]
  rfl

theorem distinct_polynomial (E : Type) [AddCommGroup E] [Module ℝ E] :
    PolynomialTest (distinct E) :=
  fun k _ => ⟨k-1,Nat.sub_le _ _,fun z => distinct_probe z le_rfl⟩

theorem distinct_rules [Fintype X] [Fintype Y] (hs : VectorSteps s m c)
    (hd : size m c ≤ d) : Rules (distinct E) s m d where
  pair := distinct_pair
  distinct _ _ h := h
  shift := distinct_shift
  align := distinct_align s m d
  detects := (distinct_polynomial E).detects hs hd distinct_shift

end LogRank.Ordered
