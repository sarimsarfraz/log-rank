module
public import LogRank.RangeSpec

/-! Compression for additive families of bounded-rank linear maps over arbitrary fields. -/
@[expose] public section
noncomputable section
namespace LogRank.BinaryPencil
open Finset
open scoped Classical Pointwise

variable {K X Y : Type} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]


open Module Submodule

omit [FiniteDimensional K Y] in
lemma map_kernel (U : Submodule K X) (A : X →ₗ[K] Y) :
    finrank K (U.map A) + finrank K (U ⊓ A.ker : Submodule K X) = finrank K U := by
  have h := (A.domRestrict U).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,
    ← finrank_map_subtype_eq,map_comap_subtype] at h
  exact h

omit [FiniteDimensional K X] [FiniteDimensional K Y] in
lemma restricted_image (U : Submodule K X) (V : Submodule K Y) (A : X →ₗ[K] Y) :
    (U ⊓ V.comap A).map A = U.map A ⊓ V := by
  apply le_antisymm (le_inf (map_mono inf_le_left) (map_le_iff_le_comap.mpr inf_le_right))
  rintro _ ⟨⟨x,hx,rfl⟩,hv⟩
  exact ⟨x,⟨hx,hv⟩,rfl⟩

lemma restrict_cost (U : Submodule K X) (V : Submodule K Y) (A : X →ₗ[K] Y) :
    finrank K (U ⊓ V.comap A : Submodule K X) +
      finrank K (V ⊔ U.map A : Submodule K Y) = finrank K U + finrank K V := by
  have h := map_kernel (U ⊓ V.comap A) A
  rw [restricted_image,inf_assoc,inf_eq_right.mpr A.ker_le_comap,inf_comm (U.map A)] at h
  have h₁ := map_kernel U A
  have h₂ := finrank_sup_add_finrank_inf_eq V (U.map A)
  omega

omit [FiniteDimensional K X] [FiniteDimensional K Y] in
lemma map_add_le (U : Submodule K X) (A B : X →ₗ[K] Y) :
    U.map (A+B) ≤ U.map A ⊔ U.map B := by
  rintro _ ⟨x,hx,rfl⟩
  exact mem_sup.mpr ⟨_,mem_map_of_mem hx,_,mem_map_of_mem hx,rfl⟩

omit [FiniteDimensional K X] [FiniteDimensional K Y] in
lemma map_sum_le (U : Submodule K X) (A B : X →ₗ[K] Y) :
    U.map A ≤ U.map B ⊔ U.map (A+B) := by
  rintro _ ⟨x,hx,rfl⟩
  exact mem_sup.mpr ⟨-B x,(U.map B).neg_mem (mem_map_of_mem hx),_,mem_map_of_mem hx,
    by simp [add_comm]⟩

omit [FiniteDimensional K X] in
/-- On shrinking U and enlarging V, at least one of B and A+B
pays for half of the rank spent in this step. -/
lemma two_choices (U : Submodule K X) (V : Submodule K Y) (A B : X →ₗ[K] Y) :
    let U' := U ⊓ V.comap A
    let V' := V ⊔ U.map A
    2 * finrank K (V' ⊔ U'.map B : Submodule K Y) + finrank K V ≤
      finrank K (V ⊔ U.map B : Submodule K Y) +
        finrank K (V ⊔ U.map (A+B) : Submodule K Y) + finrank K V' := by
  intro U' V'
  let P := V ⊔ U.map B
  let Q := V ⊔ U.map (A+B)
  let T := U'.map B
  have h₁ : T ≤ P := (map_mono inf_le_left).trans le_sup_right
  have h₂ : T ≤ Q := by
    have he := map_sum_le U' B A
    rw [add_comm B] at he
    exact he.trans (sup_le_sup (map_le_iff_le_comap.mpr inf_le_right) (map_mono inf_le_left))
  have h₃ : V' ⊔ T ≤ P ⊔ Q := by
    refine sup_le (sup_le (le_sup_left.trans le_sup_left) ?_) (h₁.trans le_sup_left)
    exact (map_sum_le U A B).trans (sup_le_sup le_sup_right le_sup_right)
  have h₄ : V ⊔ T ≤ P ⊓ Q :=
    le_inf (sup_le le_sup_left h₁) (sup_le le_sup_left h₂)
  have a := finrank_mono h₃
  have b := finrank_mono h₄
  have c := finrank_sup_add_finrank_inf_eq P Q
  have d := finrank_sup_add_finrank_inf_eq V' (V ⊔ T)
  have e := finrank_mono (show V ≤ V' ⊓ (V ⊔ T) from le_inf le_sup_left le_sup_left)
  rw [← sup_assoc,sup_eq_left.mpr (show V ≤ V' from le_sup_left)] at d
  change 2 * finrank K (V' ⊔ T : Submodule K Y) + finrank K V ≤
    finrank K P + finrank K Q + finrank K V'
  omega

theorem descend (L : Set (X →ₗ[K] Y)) (hz : 0 ∈ L)
    (hadd : ∀ A ∈ L, ∀ B ∈ L, A+B ∈ L)
    (U : Submodule K X) (V : Submodule K Y) :
    ∃ (W : Submodule K X) (Z : Submodule K Y) (B : X →ₗ[K] Y),
      B ∈ L ∧ (∀ A ∈ L, W.map A ≤ Z) ∧
      finrank K U + finrank K Z + 3 * finrank K V ≤
        finrank K W + 4 * finrank K (V ⊔ U.map B : Submodule K Y) := by
  by_cases h : ∀ A ∈ L, U.map A ≤ V
  · refine ⟨U,V,0,hz,h,?_⟩
    rw [sup_eq_left.mpr (h 0 hz)]
    omega
  push Not at h
  obtain ⟨A,ha,hA⟩ := h
  let U' := U ⊓ V.comap A
  let V' := V ⊔ U.map A
  have hu : U' < U := lt_of_le_not_ge inf_le_left fun h =>
    hA (map_le_iff_le_comap.mpr (h.trans inf_le_right))
  have hv := finrank_lt_finrank_of_lt hu
  obtain ⟨W,Z,B,hb,hc,hd⟩ := descend L hz hadd U' V'
  have h₁ := restrict_cost U V A
  have h₂ := two_choices U V A B
  dsimp only at h₂
  dsimp only [U',V'] at hd
  rcases le_total (finrank K (V ⊔ U.map B : Submodule K Y))
      (finrank K (V ⊔ U.map (A+B) : Submodule K Y)) with he|he
  · exact ⟨W,Z,A+B,hadd A ha B hb,hc,by omega⟩
  exact ⟨W,Z,B,hb,hc,by omega⟩
termination_by finrank K U

/-- A compression theorem requiring only additive closure. There is no
restriction on the cardinality of the field or on the number of maps. -/
theorem compress (L : Set (X →ₗ[K] Y)) (hz : 0 ∈ L)
    (hadd : ∀ A ∈ L, ∀ B ∈ L, A+B ∈ L) {s : ℕ}
    (h : ∀ A ∈ L, finrank K A.range ≤ s) :
    ∃ (U : Submodule K X) (V : Submodule K Y),
      (∀ A ∈ L, U.map A ≤ V) ∧ finrank K (X ⧸ U) + finrank K V ≤ 4*s := by
  obtain ⟨U,V,B,hb,hc,hd⟩ := descend L hz hadd ⊤ ⊥
  refine ⟨U,V,hc,?_⟩
  rw [finrank_top,finrank_bot,Submodule.map_top,bot_sup_eq] at hd
  have he := U.finrank_quotient_add_finrank
  have hf := h B hb
  omega

end LogRank.BinaryPencil
