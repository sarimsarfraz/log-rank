module

public import LogRank.Transversal.Spec

/-!
# Alternating differences recover the square-free coefficient at the full box
-/

@[expose] public section
noncomputable section
namespace LogRank.Transversal
open Finset
open scoped Classical

variable {I X : Type} [Fintype I]

variable {S U Z : Finset X}

def diff (S : Finset X) (f : Finset X → ℝ) : ℝ :=
  ∑ Z ∈ S.powerset, (-1:ℝ) ^ (S \ Z).card * f Z

/-- The full alternating difference kills every monomial missing a variable. -/
lemma diff_monomial (h : U ⊆ S) (c : ℝ) :
    diff S (fun Z => if U ⊆ Z then c else 0) = if U = S then c else 0 := by
  let g (i : X) : ℝ := if i ∈ U then 0 else -1
  have hleft : (∏ i ∈ S, (1 + g i)) = if U = S then 1 else 0 := by
    split_ifs with he
    · exact prod_eq_one fun i hi => by simp [g,he,hi]
    obtain ⟨i,hi,hu⟩ := not_subset.mp (fun ht => he (Subset.antisymm h ht))
    exact prod_eq_zero hi (by simp [g,hu])
  have ht (Z : Finset X) (_hz : Z ∈ S.powerset) :
      (-1:ℝ) ^ (S \ Z).card * (if U ⊆ Z then c else 0) =
        ((∏ _i ∈ Z, (1:ℝ)) * ∏ i ∈ S \ Z, g i) * c := by
    rw [prod_const_one,one_mul]
    split_ifs with hh
    · have hg (i : X) (hi : i ∈ S \ Z) : g i = -1 := by
        exact ite_eq_right (fun hu => (mem_sdiff.mp hi).2 (hh hu))
      rw [prod_congr rfl hg,prod_const]
    obtain ⟨i,hi,hm⟩ := not_subset.mp hh
    rw [prod_eq_zero (mem_sdiff.mpr ⟨h hi,hm⟩) (by simp [g,hi]),zero_mul,mul_zero]
  rw [diff,sum_congr rfl ht,← sum_mul,← Finset.prod_add,hleft]
  split_ifs <;> simp

lemma diff_expansion {A : Type} (L : Finset A) (D : A → Finset X) (c : A → ℝ)
    (f : Finset X → ℝ) (hD : ∀ a ∈ L, D a ⊆ S)
    (hf : ∀ Z ⊆ S, f Z = ∑ a ∈ L, if D a ⊆ Z then c a else 0) :
    diff S f = ∑ a ∈ L, if D a = S then c a else 0 := by
  unfold diff
  calc
    _ = ∑ Z ∈ S.powerset, ∑ a ∈ L, (-1:ℝ) ^ (S \ Z).card *
          (if D a ⊆ Z then c a else 0) :=
      sum_congr rfl fun Z hZ => by rw [hf Z (mem_powerset.mp hZ),mul_sum]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun a ha => diff_monomial (hD a ha) (c a)

lemma value_on (c : Finset X → ℝ) (h : Z ⊆ S) :
    value c Z = ∑ U ∈ S.powerset, if U ⊆ Z then c U else 0 := by
  rw [← sum_subset (powerset_mono.mpr h)]
  · exact sum_congr rfl fun U hu => (ite_eq_left (mem_powerset.mp hu)).symm
  exact fun _ _ h' => ite_eq_right (fun hu => h' (mem_powerset.mpr hu))

lemma diff_value (S : Finset X) (c : Finset X → ℝ) : diff S (value c) = c S := by
  rw [diff_expansion S.powerset id c (value c) (fun _ h => mem_powerset.mp h)
    (fun _ h => value_on c h)]
  simp

def pairs (S : Finset X) := S.powerset ×ˢ S.powerset

def contribution (S : Finset X) (c : Finset X → ℝ) (B : Finset X × Finset X) :=
  if B.1 ∪ B.2 = S then c B.1 * c B.2 else 0

theorem diff_square (S : Finset X) (c : Finset X → ℝ) :
    diff S (fun Z => value c Z ^ 2) = ∑ B ∈ pairs S, contribution S c B := by
  refine diff_expansion (pairs S) (fun B => B.1 ∪ B.2) (fun B => c B.1 * c B.2)
    (fun Z => value c Z ^ 2) ?_ ?_
  · intro B hB
    obtain ⟨h₁,h₂⟩ := mem_product.mp hB
    exact union_subset (mem_powerset.mp h₁) (mem_powerset.mp h₂)
  intro Z hZ
  rw [value_on c hZ,sq,sum_mul_sum,pairs,sum_product]
  refine sum_congr rfl fun U _ => sum_congr rfl fun V _ => ?_
  dsimp only
  by_cases hU : U ⊆ Z <;> by_cases hV : V ⊆ Z <;> simp [union_subset_iff,hU,hV]

/-- Such cancellation applies to any two real output values, including
both conventional encodings of a Boolean function. -/
theorem cancel (S : Finset X) (c : Finset X → ℝ) {lo hi : ℝ} (hn : S.Nonempty)
    (hc : c S = 0) (h : ∀ Z ⊆ S, value c Z = lo ∨ value c Z = hi) :
    ∑ B ∈ pairs S, contribution S c B = 0 := by
  rw [← diff_square]
  have he : diff S (fun _ => lo * hi) = 0 := by
    simpa [Ne.symm hn.ne_empty] using diff_monomial (empty_subset S) (lo*hi)
  calc
    _ = (lo + hi) * diff S (value c) - diff S (fun _ => lo * hi) := by
      unfold diff
      rw [mul_sum,← sum_sub_distrib]
      refine sum_congr rfl fun Z hZ => ?_
      rcases h Z (mem_powerset.mp hZ) with hh|hh <;> simp only [hh] <;> ring
    _ = 0 := by rw [diff_value,hc,he,mul_zero,sub_zero]

#print axioms cancel

end LogRank.Transversal
