module
public import Challenge

/-!
# Translation rank and the square constraint

The group may be infinite. The finite-dimensionality clause is
essential because Lean's natural-valued finrank vanishes on infinite
dimensions. A product of two elements of an s-dimensional function
space lies in the span of the s² ordered products of basis elements.
-/
@[expose] public section
noncomputable section
namespace LogRank.Flat
open Module Submodule
open scoped Classical

variable {G : Type} [AddCommGroup G]

def translate (f : G → ℝ) (a : G) : G → ℝ := fun x => f (a+x)

def hull (f : G → ℝ) : Submodule ℝ (G → ℝ) :=
  span ℝ (Set.range (translate f))

def RankLE (f : G → ℝ) (r : ℕ) : Prop :=
  Module.Finite ℝ (hull f) ∧ finrank ℝ (hull f) ≤ r

variable {f : G → ℝ} {r : ℕ}

lemma translate_mem (f : G → ℝ) (a : G) : translate f a ∈ hull f :=
  subset_span (Set.mem_range_self a)

lemma rankLE_of_mem {U : Submodule ℝ (G → ℝ)} [Module.Finite ℝ U] (hu : finrank ℝ U ≤ r)
    (h : ∀ a, translate f a ∈ U) : RankLE f r := by
  have hl : hull f ≤ U := span_le.mpr (by rintro _ ⟨a,rfl⟩; exact h a)
  exact ⟨Module.Finite.of_injective (inclusion hl) (inclusion_injective hl),
    (Submodule.finrank_mono hl).trans hu⟩

lemma RankLE.offset (h : RankLE f r) (a : G) : RankLE (translate f a) r := by
  let := h.1
  exact rankLE_of_mem h.2 fun b => by
    rw [show Flat.translate (Flat.translate f a) b = Flat.translate f (a+b) from
      funext fun z => congrArg f (add_assoc a b z).symm]
    exact translate_mem f (a+b)

omit [AddCommGroup G] in
private lemma product_span {ι : Type} (v : ι → G → ℝ)
    (U : Submodule ℝ (G → ℝ)) (h : ∀ i j, v i * v j ∈ U)
    {x y : G → ℝ} (hx : x ∈ span ℝ (Set.range v)) (hy : y ∈ span ℝ (Set.range v)) :
    x * y ∈ U := by
  refine span_induction₂ (p := fun a b _ _ => a * b ∈ U) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
  · rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    exact h i j
  · simp
  · simp
  · intro a b c _ _ _ h₁ h₂
    rw [add_mul]
    exact U.add_mem h₁ h₂
  · intro a b c _ _ _ h₁ h₂
    rw [mul_add]
    exact U.add_mem h₁ h₂
  · intro c a b _ _ h
    rw [smul_mul_assoc]
    exact U.smul_mem c h
  · intro c a b _ _ h
    rw [mul_smul_comm]
    exact U.smul_mem c h

/-- The rank bound for the sign constraint uses ordered pairs and the
constant function. It is valid for every real-valued function. -/
theorem RankLE.square (h : RankLE f r) : RankLE (fun z => f z ^ 2 - 1) (r^2+1) := by
  let := h.1
  let s := finrank ℝ (hull f)
  let b := finBasis ℝ (hull f)
  let v (i : Fin s) := (hull f).subtype (b i)
  have hv : span ℝ (Set.range v) = hull f := by
    have he : Set.range v = (hull f).subtype '' Set.range b := by
      ext x
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨_,⟨i,rfl⟩,rfl⟩
      · rintro ⟨_,⟨i,rfl⟩,rfl⟩
        exact ⟨i,rfl⟩
    rw [he,span_image,b.span_eq,map_subtype_top]
  let w : Option (Fin s × Fin s) → G → ℝ
    | none => 1
    | some (i,j) => v i * v j
  let U := span ℝ (Set.range w)
  let : Module.Finite ℝ U := Module.Finite.span_of_finite ℝ (Set.finite_range w)
  have hu : finrank ℝ U ≤ r^2+1 := by
    refine (finrank_range_le_card (R := ℝ) w).trans ?_
    rw [Fintype.card_option,Fintype.card_prod,Fintype.card_fin,← sq]
    exact Nat.add_le_add_right (Nat.pow_le_pow_left h.2 _) _
  have hprod (i j : Fin s) : v i * v j ∈ U := subset_span ⟨some (i,j),rfl⟩
  have hone : (1 : G → ℝ) ∈ U := subset_span ⟨none,rfl⟩
  apply rankLE_of_mem hu
  intro a
  have ha : Flat.translate f a ∈ span ℝ (Set.range v) := hv.symm ▸ translate_mem f a
  simp only [sq]
  exact U.sub_mem (product_span v U hprod ha ha) hone

end LogRank.Flat
