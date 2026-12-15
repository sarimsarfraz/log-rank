module
public import LogRank.InverseProduct.Blocks

/-! The block ranks add up exactly to the rank of the full product matrix. -/
@[expose] public section
noncomputable section
namespace LogRank.InverseProduct
open Finset
open scoped Classical Pointwise

variable {S : Type} [Monoid S] [StarMul S] [IsInverse S] [Fintype S]


variable (f : S → Bool)

abbrev cols (M : Matrix S S ℝ) := Submodule.span ℝ (Set.range M.col)

omit [Monoid S] [StarMul S] [IsInverse S] [Fintype S] in
lemma standard_column (M : Matrix S S ℝ) (y : S) : M.col y ∈ cols M :=
  Submodule.subset_span (Set.mem_range_self _)

lemma sum_cols (d : Idem S) (y : S) :
    ∑ a ∈ below d, (block f a).col y = (table f).col (d.val*y) := by
  ext x
  rw [Finset.sum_apply x (below d) (fun a => (block f a).col y)]
  simp only [Matrix.col_apply,block_sum,table,Matrix.of_apply,mul_assoc]

lemma col_subspace (a : Idem S) : cols (block f a) ≤ cols (table f) := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    apply Submodule.span_le.mpr
    rintro _ ⟨y,rfl⟩
    have he := sum_cols f a y
    rw [← add_sum_erase _ _ (mem_below.mpr le_rfl),← eq_sub_iff_add_eq] at he
    rw [he]
    refine (cols (table f)).sub_mem (standard_column _ _) ((cols _).sum_mem ?_)
    intro b hb
    obtain ⟨hne,hba⟩ := mem_erase.mp hb
    exact ih b (lt_of_le_of_ne (mem_below.mp hba) hne) (standard_column _ _)

lemma acts (a b : Idem S) {v : S → ℝ} (hv : v ∈ cols (block f a)) (x : S) :
    v (x*b.val) = if a ≤ b then v x else 0 := by
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨y,rfl⟩ := hw
    exact block_restrict f a b x y
  | zero => simp
  | add v w _ _ ih ik =>
    by_cases h : a ≤ b <;> simp [ih,ik,h]
  | smul c v _ ih =>
    by_cases h : a ≤ b <;> simp [ih,h]

def assemble : ((a : Idem S) → cols (block f a)) →ₗ[ℝ] (S → ℝ) where
  toFun u := ∑ a, (u a).val
  map_add' u v := by simp [sum_add_distrib]
  map_smul' c u := by simp [smul_sum]

lemma assemble_eval (u : (a : Idem S) → cols (block f a)) (x : S) (d : Idem S) :
    assemble f u (x*d.val) = ∑ a ∈ below d, (u a).val x := by
  change (∑ a, (u a).val) (x*d.val) = _
  rw [Finset.sum_apply (x*d.val) univ (fun a => (u a).val),below,sum_filter]
  exact sum_congr rfl fun a _ => acts f a d (u a).property x

lemma assemble_injective : Function.Injective (assemble f) := by
  intro u v h
  ext a x
  refine triangular_unique (fun b => (u b).val x) (fun b => (v b).val x) a ?_
  intro d _
  rw [← assemble_eval,← assemble_eval,h]

lemma assemble_range : (assemble f).range = cols (table f) := by
  apply le_antisymm
  · rintro _ ⟨u,rfl⟩
    exact (cols _).sum_mem fun a _ => col_subspace f a (u a).property
  apply Submodule.span_le.mpr
  rintro _ ⟨y,rfl⟩
  refine ⟨fun a => ⟨(block f a).col y,standard_column _ _⟩,?_⟩
  change ∑ a, (block f a).col y = (table f).col y
  simpa [below] using sum_cols f ⊤ y

theorem sum_rank : ∑ a : Idem S, (block f a).rank = (table f).rank := by
  have h := (LinearEquiv.ofInjective (assemble f) (assemble_injective f)).finrank_eq
  rw [Module.finrank_pi_fintype,assemble_range] at h
  simp only [Matrix.rank_eq_finrank_span_cols]
  exact h

def active : Finset (Idem S) := univ.filter fun a => ∃ x y, block f a x y ≠ 0

lemma mem_active {a : Idem S} : a ∈ active f ↔ ∃ x y, block f a x y ≠ 0 := by simp [active]

lemma active_rank {a : Idem S} (ha : a ∈ active f) : 0 < (block f a).rank := by
  rw [Matrix.rank_eq_finrank_span_cols,Module.finrank_pos_iff]
  obtain ⟨x,y,hxy⟩ := (mem_active f).mp ha
  refine ⟨⟨(block f a).col y,standard_column _ _⟩,0,?_⟩
  intro he
  exact hxy (congrArg (fun v : cols (block f a) => v.val x) he)

lemma card_active : (active f).card ≤ (table f).rank := by
  calc
    _ = ∑ _a ∈ active f, 1 := by simp
    _ ≤ ∑ a ∈ active f, (block f a).rank :=
      sum_le_sum fun _ ha => active_rank f ha
    _ ≤ ∑ a : Idem S, (block f a).rank := sum_le_sum_of_subset (subset_univ _)
    _ = _ := sum_rank f

end LogRank.InverseProduct
