module
public import LogRank.Fractional.Sparse.Overhead
public import LogRank.Fractional.Dense

/-!
# Transferring subgroup bounds to sparse popular products

Only the communication theorem for groups embedding into G is used.
The structural argument and the reduction hold for all finite groups.
-/
@[expose] public section
noncomputable section
namespace LogRank.Fractional
open Finset Sparse Real
open scoped Classical

def subgroupBound (G : Type) [Group G] (C β : ℝ) : Prop :=
  ∀ (L : Type) [Group L] [Fintype L] (ι : L →* G), Function.Injective ι →
    ∀ F : L → Bool, ∃ b : ℕ, Protocol (fun x y => F (x*y)) b ∧
      (b:ℝ) ≤ exp (C * log (2*((productMatrix F).rank:ℝ)) ^ β)

def sparseCost (r : ℕ) (δ C β : ℝ) :=
  exp (10^6 * ((δ⁻¹)^4 * log (2/δ))) * log (2*(r:ℝ)) +
    exp (C * (500 * (δ⁻¹)^4 * log (2*(r:ℝ)/δ)) ^ β)

variable {G : Type} [Group G] {δ C β : ℝ} {A B : Finset G}

lemma subgroupBound.budget (h : subgroupBound G C β) (hC : 0 ≤ C) (hβ : 0 ≤ β)
    (hd : 0 < δ) (hu : δ ≤ 1) {r : ℕ} (hr : 1 ≤ r) :
    Budget G (2*rankCap r (coverage δ))
      ⌊exp (C * (500 * (δ⁻¹)^4 * log (2*(r:ℝ)/δ)) ^ β)⌋₊ := by
  intro L _ _ D F hF
  obtain ⟨b,hp,hb⟩ := h L D.map D.inj F
  have hR := sign_rank_pos F univ_nonempty univ_nonempty
  rw [rankOn_univ] at hR
  have hR' : 1 ≤ ((productMatrix F).rank:ℝ) := Nat.one_le_cast.mpr hR
  refine hp.mono (Nat.le_floor (hb.trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (rpow_le_rpow (log_nonneg (by linarith)) ?_ hβ) hC))))
  exact (log_le_log (by positivity) (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr hF) (by norm_num))).trans (leaf_rank_log hd hu hr)

lemma popular_sparse (ha : A.Nonempty) (hb : B.Nonempty) (hd : 0 < δ)
    (hp : ∀ a ∈ A, ∀ b ∈ B, δ * (max A.card B.card:ℕ) ≤ ((representations A B (a*b)).card:ℝ)) :
    Popular A B (max A.card B.card:ℕ) δ := by
  refine ⟨ha,hb,Nat.cast_le.mpr (le_max_left _ _),Nat.cast_le.mpr (le_max_right _ _),hd,?_⟩
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_productSet.mp hz
  exact hp x hx y hy

theorem sparse_transfer [Fintype G] (h : subgroupBound G C β) (hC : 0 ≤ C) (hβ : 0 ≤ β)
    (f : G → Bool) (ha : A.Nonempty) (hb : B.Nonempty) (hd : 0 < δ)
    (hp : ∀ a ∈ A, ∀ b ∈ B, δ * (max A.card B.card:ℕ) ≤ ((representations A B (a*b)).card:ℝ)) :
    ∃ n : ℕ, Protocol (fun x : A => fun y : B => f (x.val*y.val)) n ∧
      (n:ℝ) ≤ sparseCost (rankOn (productMatrix f) A B) δ C β := by
  have he := popular_sparse ha hb hd hp
  have hr := sign_rank_pos f ha hb
  refine ⟨_,sparse_protocol he hr (f := f) le_rfl (h.budget hC hβ hd he.one hr),?_⟩
  rw [Nat.cast_add,add_comm,sparseCost]
  exact add_le_add (overhead_le hd he.one hr) (Nat.floor_le (exp_pos _).le)

end LogRank.Fractional
