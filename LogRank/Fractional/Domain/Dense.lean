module
public import LogRank.Fractional.Domain.Cosets
public import LogRank.Fractional.Domain.Fill

/-!
# Rank completion for dense popular products

Every product in the partial domain must have sufficiently many
representations compared with the group size. No assumption is made
on the density of the complement of the product set.
-/
@[expose] public section
noncomputable section
namespace LogRank.Fractional
open Finset Real Margin
open scoped Classical

def splitCap (r : ℕ) (δ α : ℝ) := ⌈indexBound δ (tolerance r α)⌉₊

lemma splitCap_pos (r : ℕ) (δ : ℝ) {α : ℝ} (ha : 0 < α) :
    0 < splitCap r δ α := by
  have ht := tolerance_pos r ha
  apply Nat.ceil_pos.mpr
  unfold indexBound
  positivity

def denseRank (r : ℕ) (δ : ℝ) :=
  (splitCap r δ δ)^(2 * rounds δ) * (2 * rankCap r δ)

variable {G : Type} [Group G] [Fintype G] {A B : Finset G} {δ : ℝ} {r : ℕ}

namespace Frame

def Extends (f : G → Bool) (T : Finset G) {L : Type} [Group L] [Fintype L] (C : Frame G L)
    (r : ℕ) := ∃ F : L → Bool, (∀ x ∈ C.pull T, F x = f (C.eval x)) ∧ (productMatrix F).rank ≤ r

omit [Fintype G] in
lemma assemble {L : Type} [Group L] [Fintype L] (C : Frame G L) (f : G → Bool) (T : Finset G)
    (K : Subgroup L) (z : L) (r : ℕ)
    (h : ∀ g, (C.sub K g z).Extends f T r) :
    C.Extends f T (K.index^2 * r) := by
  choose F hF hR using h
  let W (q : L ⧸ K) := F q.out
  refine ⟨Cosets.join K z W,?_,Cosets.rank_join K z W (fun q => hR q.out)⟩
  intro x hx
  let q := Cosets.key K (x*z⁻¹)
  let k := Cosets.coord K (x*z⁻¹)
  have he : (C.sub K q.out z).eval k = C.eval x := by
    rw [eval_sub]
    unfold q k
    rw [Cosets.reconstruct,inv_mul_cancel_right]
  have hk : k ∈ (C.sub K q.out z).pull T := by
    rw [mem_pull,he]
    exact (mem_pull _ _ _).mp hx
  exact (hF q.out k hk).trans (congrArg f he)

end Frame

theorem dense_completion_bound (f : G → Bool) (h : Popular A B (Fintype.card G) δ)
    (hr : 1 ≤ r) (hrk : rankOn (productMatrix f) A B ≤ r) :
    ∃ F : G → Bool, (∀ x ∈ productSet A B, F x = f x) ∧
      (productMatrix F).rank ≤ denseRank r δ := by
  let s := splitCap r δ δ
  let k := 2 * rankCap r δ
  let P : Frame.Demand G := fun {_} _ _ C n =>
    C.Extends f (productSet A B) (s^(2*n)*k)
  suffices he : P (Frame.base G) (rounds δ) by
    obtain ⟨F,hF,hR⟩ := he
    exact ⟨F,fun x hx => by simpa using hF x (by simpa using hx),hR⟩
  refine (Frame.base G).descend h.gap (tolerance_pos r h.pos) (tolerance_le _ _) P ?_ ?_
  · intro L _ _ C _ hm n
    have hc (z : L) (hz : z ∈ C.pull (productSet A B)) (_ : z ∉ (∅ : Finset L)) :
        C.Covered A B univ δ z := by
      refine ⟨?_,fun _ _ _ => mem_univ _⟩
      rw [card_univ]
      exact h.many _ ((C.mem_pull _ _).mp hz)
    have he : ((∅ : Finset L).card:ℝ) ≤ tolerance r δ * Fintype.card L := by
      have ht := tolerance_pos r h.pos
      rw [card_empty,Nat.cast_zero]
      positivity
    obtain ⟨F,hF,hR⟩ := Frame.fill f hr hrk univ_nonempty h.pos h.one hm he hc
    refine ⟨F,fun z hz => hF z hz (notMem_empty _),hR.trans ?_⟩
    exact Nat.le_mul_of_pos_left _ (pow_pos (splitCap_pos _ _ h.pos) _)
  intro L _ _ C _ K z hi n ih
  have h₁ : K.index ≤ s := Nat.cast_le (α := ℝ) |>.mp (hi.trans (Nat.le_ceil _))
  obtain ⟨F,hF,hR⟩ := C.assemble f _ K z (s^(2*n)*k) ih
  refine ⟨F,hF,hR.trans ?_⟩
  rw [Nat.mul_succ,add_comm,pow_add,mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h₁ 2)

end LogRank.Fractional
