module
public import LogRank.Tangent.Sign

/-! Counting all feasible sign rows, with antipodes identified exactly. -/
@[expose] public section
noncomputable section
namespace LogRank.Tangent
open Entropy PowersEntropy SongZhang SongZhang.Gram Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X Y ι : Type} [Fintype X] [Fintype Y] [Fintype ι] [DecidableEq ι]
  {p : Law Y} {y : Y → ι → ℝ} {L : ℝ}


def locus (y : Y → ι → ℝ) : Set (ι → ℝ) :=
  {x | ∀ j, (x ⬝ᵥ y j)^2 = 1}

def oriented (y : Y → ι → ℝ) (j : Y) : Set (ι → ℝ) :=
  {x | x ∈ locus y ∧ x ⬝ᵥ y j = 1}

theorem locus_finite (hp : White p y) : (locus y).Finite := by
  let c : locus y → Y → Bool := fun x j => decide (x.val ⬝ᵥ y j = 1)
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective c
  intro u v h
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply dot_eq_zero.mp
  rw [← white_quad hp]
  suffices he : (fun j => ((u.val - v.val) ⬝ᵥ y j)^2) = fun _ => 0 by
    rw [he,p.E_const]
  ext j
  have h₁ := congrFun h j
  have h₂ := sq_eq_one_iff.mp (u.property j)
  have h₃ := sq_eq_one_iff.mp (v.property j)
  rw [sub_dotProduct]
  rcases h₂ with h₂|h₂ <;> rcases h₃ with h₃|h₃ <;> norm_num [c,h₂,h₃] at h₁ <;> norm_num [h₂,h₃]

omit [Fintype Y] [DecidableEq ι] in
lemma neg_locus {x : ι → ℝ} (hx : x ∈ locus y) : -x ∈ locus y := by
  intro i
  rw [neg_dotProduct,neg_sq,hx i]

def orient (j : Y) (x : locus y) : oriented y j :=
  if h : x.val ⬝ᵥ y j = 1 then ⟨x.val,x.property,h⟩
  else ⟨-x.val,neg_locus x.property,by
    rw [neg_dotProduct,(sq_eq_one_iff.mp (x.property j)).resolve_left h,neg_neg]⟩

def signedPair (y : Y → ι → ℝ) (j : Y) : locus y ≃ Bool × oriented y j where
  toFun x := (decide (x.val ⬝ᵥ y j = 1),orient j x)
  invFun
    | (true,z) => ⟨z.val,z.property.1⟩
    | (false,z) => ⟨-z.val,neg_locus z.property.1⟩
  left_inv x := by
    apply Subtype.ext
    by_cases h : x.val ⬝ᵥ y j = 1 <;> simp [h,orient]
  right_inv := by
    rintro ⟨b,z⟩
    cases b <;> apply Prod.ext
    · norm_num [neg_dotProduct,z.property.2]
    · apply Subtype.ext
      norm_num [orient,neg_dotProduct,z.property.2]
    · simp [z.property.2]
    · apply Subtype.ext
      simp [orient,z.property.2]

omit [Fintype Y] [DecidableEq ι] in
lemma oriented_lines (y : Y → ι → ℝ) (k : Y) :
    ∀ i j : oriented y k, i ≠ j → i.val ≠ j.val ∧ i.val ≠ -j.val := by
  intro i j h
  refine ⟨fun he => h (Subtype.ext he),fun he => ?_⟩
  have t := i.property.2
  rw [he,neg_dotProduct,j.property.2] at t
  norm_num at t

theorem sign_cardinality (hp : White p y) (h : Quadratic p y L)
    (hr : 2 ≤ Fintype.card ι) (hx : (locus y).Nonempty) :
    (locus y).Finite ∧ 2 ≤ L ∧
    log ((Nat.card (locus y):ℝ)/2) ≤ 24*L*log (2+(Fintype.card ι:ℝ)/L)^2 := by
  obtain ⟨k,_⟩ := p.exists_pos
  have hi := locus_finite hp
  have ho : (oriented y k).Finite := hi.subset fun _ hu => hu.1
  let := ho.fintype
  have : Nonempty (oriented y k) := ⟨orient k ⟨hx.choose,hx.choose_spec⟩⟩
  have hs (i : oriented y k) := i.property.1
  have ht := sign_lines hp (s := Subtype.val) hs h hr (oriented_lines y k)
  rw [Nat.card_congr (signedPair y k),Nat.card_prod,Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat,
    mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact ⟨hi,ht⟩

end LogRank.Tangent
