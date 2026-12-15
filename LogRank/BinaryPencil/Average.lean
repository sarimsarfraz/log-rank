module
public import LogRank.BinaryPencil.Compression

/-! Compression by twice the average rank over a finite additive family. -/
@[expose] public section
noncomputable section
namespace LogRank.BinaryPencil
open Finset
open scoped Classical Pointwise

variable {K X Y : Type} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]


open Module Submodule

omit [FiniteDimensional K X] in
/-- Restricting the domain and taking a quotient of the codomain are alternative moves.
For each test map B, the two new image dimensions are bounded using B and its translate. -/
lemma rank_diamond (U : Submodule K X) (V : Submodule K Y) (A B : X →ₗ[K] Y) :
    finrank K (V ⊔ (U ⊓ V.comap A).map B : Submodule K Y) +
      finrank K (V ⊔ U.map A ⊔ U.map B : Submodule K Y) ≤
    finrank K (V ⊔ U.map B : Submodule K Y) +
      finrank K (V ⊔ U.map (A+B) : Submodule K Y) := by
  let P := V ⊔ U.map B
  let Q := V ⊔ U.map (A+B)
  let U' := U ⊓ V.comap A
  have h₁ : U'.map B ≤ P := (map_mono inf_le_left).trans le_sup_right
  have h₂ : U'.map B ≤ Q := by
    have he := map_sum_le U' B A
    rw [add_comm B] at he
    exact he.trans (sup_le_sup (map_le_iff_le_comap.mpr inf_le_right) (map_mono inf_le_left))
  have h₃ : V ⊔ U.map A ⊔ U.map B ≤ P ⊔ Q := by
    refine sup_le (sup_le (le_sup_left.trans le_sup_left) ?_) (le_sup_right.trans le_sup_left)
    exact (map_sum_le U A B).trans (sup_le_sup le_sup_right le_sup_right)
  have h₄ : V ⊔ U'.map B ≤ P ⊓ Q :=
    le_inf (sup_le le_sup_left h₁) (sup_le le_sup_left h₂)
  exact (Nat.add_le_add (finrank_mono h₄) (finrank_mono h₃)).trans_eq
    ((Nat.add_comm _ _).trans (finrank_sup_add_finrank_inf_eq P Q))

variable {I : Type} [Fintype I] [AddGroup I]
  (L : I →+ (X →ₗ[K] Y))

def total (U : Submodule K X) (V : Submodule K Y) :=
  ∑ i, finrank K (V ⊔ U.map (L i) : Submodule K Y)

omit [FiniteDimensional K X] in
theorem total_diamond (U : Submodule K X) (V : Submodule K Y) (a : I) :
    total L (U ⊓ V.comap (L a)) V + total L U (V ⊔ U.map (L a)) ≤ 2 * total L U V := by
  have h := sum_le_sum (s := univ) fun i _ => rank_diamond U V (L a) (L i)
  simp only [sum_add_distrib] at h
  have he := Equiv.sum_comp (Equiv.addLeft a)
    (fun i => finrank K (V ⊔ U.map (L i) : Submodule K Y))
  unfold total
  rw [two_mul]
  refine h.trans_eq (congrArg (_ + ·) (Eq.trans (sum_congr rfl ?_) he))
  intro i _
  rw [Equiv.coe_addLeft, _root_.map_add]

theorem descend_average (U : Submodule K X) (V : Submodule K Y) :
    ∃ (W : Submodule K X) (Z : Submodule K Y),
      (∀ i, W.map (L i) ≤ Z) ∧
      Fintype.card I * finrank K U + Fintype.card I * finrank K V +
        Fintype.card I * finrank K Z ≤
      Fintype.card I * finrank K W + 2 * total L U V := by
  by_cases h : ∀ i, U.map (L i) ≤ V
  · refine ⟨U,V,h,?_⟩
    have he : total L U V = Fintype.card I * finrank K V := by
      trans ∑ _ : I, finrank K V
      · exact sum_congr rfl fun i _ => by rw [sup_eq_left.mpr (h i)]
      simp
    rw [he]
    omega
  push Not at h
  obtain ⟨a,ha⟩ := h
  let U' := U ⊓ V.comap (L a)
  let V' := V ⊔ U.map (L a)
  have hu : U' < U := lt_of_le_not_ge inf_le_left fun h =>
    ha (map_le_iff_le_comap.mpr (h.trans inf_le_right))
  have hv : V < V' := lt_of_le_not_ge le_sup_left fun h => ha (le_sup_right.trans h)
  have hu' := finrank_lt_finrank_of_lt hu
  have hv' := finrank_lt_finrank_of_lt hv
  have hq := V.finrank_quotient_add_finrank
  have hq' := V'.finrank_quotient_add_finrank
  have hd : total L U' V + total L U V' ≤ 2 * total L U V := total_diamond L U V a
  have hc : finrank K U' + finrank K V' = finrank K U + finrank K V :=
    restrict_cost U V (L a)
  have hc' := congrArg (Fintype.card I * ·) hc
  rw [mul_add,mul_add] at hc'
  by_cases he : 2 * total L U' V + Fintype.card I * finrank K U ≤
      2 * total L U V + Fintype.card I * finrank K U'
  · obtain ⟨W,Z,hw,he'⟩ := descend_average U' V
    exact ⟨W,Z,hw,by omega⟩
  obtain ⟨W,Z,hw,he'⟩ := descend_average U V'
  exact ⟨W,Z,hw,by omega⟩
termination_by finrank K U + finrank K (Y ⧸ V)
decreasing_by
  all_goals
    simp only [U',V'] at *
    omega

/-- Additive families admit a compression costing at most twice their mean rank. -/
theorem average_compression :
    ∃ (W : Submodule K X) (Z : Submodule K Y),
      (∀ i, W.map (L i) ≤ Z) ∧
      Fintype.card I * (finrank K (X ⧸ W) + finrank K Z) ≤
        2 * ∑ i, finrank K (L i).range := by
  obtain ⟨W,Z,hw,hc⟩ := descend_average L ⊤ ⊥
  refine ⟨W,Z,hw,?_⟩
  have hx : total L ⊤ ⊥ = ∑ i, finrank K (L i).range := by
    exact sum_congr rfl fun i _ => by rw [Submodule.map_top,bot_sup_eq]
  rw [hx,finrank_top,finrank_bot] at hc
  have he := congrArg (Fintype.card I * ·) W.finrank_quotient_add_finrank
  rw [mul_add] at he
  rw [mul_add]
  omega


theorem bounded_compression {s : ℕ} (h : ∀ i, finrank K (L i).range ≤ s) :
    ∃ (W : Submodule K X) (Z : Submodule K Y),
      (∀ i, W.map (L i) ≤ Z) ∧ finrank K (X ⧸ W) + finrank K Z ≤ 2*s := by
  obtain ⟨W,Z,hw,hc⟩ := average_compression L
  refine ⟨W,Z,hw, Nat.le_of_mul_le_mul_left ?_ (Fintype.card_pos (α := I))⟩
  have he := sum_le_sum (s := univ) (fun i _ => h i)
  rw [sum_const,card_univ,smul_eq_mul] at he
  exact hc.trans ((Nat.mul_le_mul_left 2 he).trans_eq (mul_left_comm _ _ _))

end LogRank.BinaryPencil
