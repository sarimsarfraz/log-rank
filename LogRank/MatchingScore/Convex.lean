module
public import LogRank.Matching.Basic
public import Mathlib.Analysis.Convex.Combination

/-! The supporting inequality and the barycenter of its minimizing vertices. -/
@[expose] public section
noncomputable section
namespace LogRank.Matching.Raise
open Finset
open scoped Classical Pointwise

variable {V E : Type} [Fintype E] {G : Network V E} {M A : Finset E} {F : Finset (Finset E)}


lemma vec_dot (M : Finset E) (c : E → ℝ) : vec M ⬝ᵥ c = ∑ e ∈ M, c e := by
  simp [dotProduct,vec,ite_mul]

lemma penalized (A N : Finset E) (c : E → ℝ) (k : ℕ) :
    vec N ⬝ᵥ (c - (k:ℝ) • vec A) =
      (∑ e ∈ N, c e) - (k:ℝ) * ((A ∩ N).card:ℝ) := by
  rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,vec_dot,vec_dot,vec_sum]

/-- Penalize each missing required edge by the current floor. This gives one
linear inequality valid on the whole matching polytope. -/
lemma penalty {a : ℝ} {k : ℕ} {c : E → ℝ}
    (hpos : ∀ N, IsPerfect G N → 0 ≤ a + ∑ e ∈ N, c e)
    (hlow : ∀ N, IsPerfect G N → A ⊆ N → (k:ℝ) ≤ a + ∑ e ∈ N, c e)
    {x : E → ℝ} (hx : x ∈ convexHull ℝ (points G)) :
    (k:ℝ) - a - (k:ℝ)*A.card ≤ x ⬝ᵥ (c - (k:ℝ) • vec A) := by
  have hi : IsLinearMap ℝ (fun z : E → ℝ => z ⬝ᵥ (c - (k:ℝ) • vec A)) :=
    ⟨fun _ _ => add_dotProduct ..,fun _ _ => smul_dotProduct ..⟩
  refine convexHull_min ?_ (convex_halfSpace_ge hi _) hx
  rintro _ ⟨N,hN,rfl⟩
  rw [Set.mem_ofPred,penalized]
  by_cases h : A ⊆ N
  · rw [inter_eq_left.mpr h]
    linarith [hlow N hN h]
  have hlt : (A ∩ N).card < A.card := card_lt_card <|
    ssubset_def.mpr ⟨inter_subset_left,fun hh => h (hh.trans inter_subset_right)⟩
  have hc : (((A ∩ N).card:ℝ) + 1) ≤ A.card := by exact_mod_cast Nat.succ_le_of_lt hlt
  linarith [hpos N hN,mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) k)]

def mean (F : Finset (Finset E)) : E → ℝ := (F.card:ℝ)⁻¹ • ∑ N ∈ F, vec N

omit [Fintype E] in
lemma card_pos_real (hn : F.Nonempty) : 0 < (F.card:ℝ) :=
  Nat.cast_pos.mpr (card_pos.mpr hn)

lemma mean_mem (hn : F.Nonempty) (hp : ∀ N ∈ F, IsPerfect G N) :
    mean F ∈ convexHull ℝ (points G) := by
  have h := card_pos_real hn
  rw [mean,smul_sum]
  refine (convex_convexHull ℝ (points G)).sum_mem (fun _ _ => inv_nonneg.mpr h.le)
    ?_ (fun i hi => subset_convexHull ℝ _ ⟨i,hp i hi,rfl⟩)
  rw [sum_const,nsmul_eq_mul,mul_inv_cancel₀ h.ne']

lemma mean_dot (F : Finset (Finset E)) (d : E → ℝ) :
    mean F ⬝ᵥ d = (F.card:ℝ)⁻¹ * ∑ N ∈ F, vec N ⬝ᵥ d := by
  rw [mean,smul_dotProduct,sum_dotProduct,smul_eq_mul]

lemma mean_minimal (hn : F.Nonempty) {d : E → ℝ} {r : ℝ}
    (h : ∀ N ∈ F, vec N ⬝ᵥ d = r) : mean F ⬝ᵥ d = r := by
  rw [mean_dot,sum_eq_card_nsmul h,nsmul_eq_mul,← mul_assoc,
    inv_mul_cancel₀ (card_pos_real hn).ne',one_mul]

lemma minimal_of_mean (hn : F.Nonempty) {d : E → ℝ} {r : ℝ}
    (h : ∀ N ∈ F, r ≤ vec N ⬝ᵥ d) (hm : mean F ⬝ᵥ d = r) :
    ∀ N ∈ F, vec N ⬝ᵥ d = r := by
  intro N hN
  refine (h N hN).eq_or_lt.resolve_right ?_ |>.symm
  intro hlt
  have hh := sum_lt_sum h ⟨N,hN,hlt⟩
  rw [sum_const,nsmul_eq_mul] at hh
  rw [mean_dot] at hm
  rw [← hm,← mul_assoc,mul_inv_cancel₀ (card_pos_real hn).ne',one_mul] at hh
  exact lt_irrefl _ hh

end LogRank.Matching.Raise
