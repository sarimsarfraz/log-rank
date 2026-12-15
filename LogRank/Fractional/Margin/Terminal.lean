module
public import LogRank.Fractional.Margin.Means

/-!
# Finding a set with a stable majority profile

At each step choose one side of a split according to a running vector.
Updating the vector towards that side lowers the squared distance to
every surviving point by a fixed amount. This gives the depth bound
without a separate binary-tree construction.
-/
@[expose] public section
noncomputable section
namespace LogRank.Fractional.Margin
open Finset Real
open scoped Classical RealInnerProductSpace

variable {X Y : Type}
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def rounds (δ : ℝ) : ℕ := ⌈64 / δ^2⌉₊ + 1

lemma rounds_bound {δ : ℝ} (hd : 0 < δ) : 64 ≤ (rounds δ:ℝ) * δ^2 := by
  rw [← div_le_iff₀ (by positivity)]
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))

structure Gap (P : X → Y → Prop) (u : X → V) (v : Y → V) (N δ : ℝ) : Prop where
  pos : 0 < N
  dpos : 0 < δ
  one : δ ≤ 1
  left : ∀ x, ‖u x‖^2 ≤ N
  right : ∀ y, ‖v y‖^2 ≤ N
  hit : ∀ x y, P x y → δ * N ≤ ⟪u x,v y⟫
  miss : ∀ x y, ¬P x y → ⟪u x,v y⟫ = 0

def Stable (P : X → Y → Prop) (S : Finset Y) (τ : ℝ) : Prop :=
  ∀ x, ((S.filter fun y => ¬P x y).card:ℝ) ≤ τ * S.card ∨
    ((S.filter fun y => P x y).card:ℝ) ≤ τ * S.card

variable {P : X → Y → Prop} {u : X → V} {v : Y → V} {N δ τ : ℝ}

namespace Gap

lemma split (h : Gap P u v N δ) (w : V) (S : Finset Y) (hn : ¬ Stable P S τ) :
    ∃ W ⊆ S, τ * S.card < (W.card:ℝ) ∧ ∃ z : V, ∀ y ∈ W,
      ‖v y - z‖^2 + (δ/2)^2*N ≤ ‖v y - w‖^2 := by
  unfold Stable at hn
  push Not at hn
  obtain ⟨x,hm,hp⟩ := hn
  have hc : 0 ≤ δ/2 := by have := h.dpos; positivity
  by_cases hx : ⟪u x,w⟫ ≤ δ/2 * N
  · refine ⟨S.filter (fun y => P x y),filter_subset _ _,hp,w + (δ/2) • u x,fun y hy => ?_⟩
    rw [← sub_sub]
    apply distance_drop (h.left x) hc
    rw [inner_sub_right]
    linarith only [hx,h.hit x y (mem_filter.mp hy).2]
  refine ⟨S.filter (fun y => ¬P x y),filter_subset _ _,hm,w + (δ/2) • (-u x),fun y hy => ?_⟩
  rw [← sub_sub]
  apply distance_drop (by rw [norm_neg]; exact h.left x) hc
  rw [inner_neg_left,inner_sub_right,h.miss x y (mem_filter.mp hy).2]
  linarith

lemma terminal_aux (h : Gap P u v N δ) (ht : 0 < τ) (ht' : τ ≤ 1) (s : ℕ)
    (S : Finset Y) (hs : S.Nonempty) (w : V)
    (hw : ∀ y ∈ S, ‖v y - w‖^2 < (s:ℝ) * ((δ/2)^2*N)) :
    ∃ W ⊆ S, W.Nonempty ∧ τ^s * S.card ≤ (W.card:ℝ) ∧ Stable P W τ := by
  induction s generalizing S w with
  | zero =>
    obtain ⟨y,hy⟩ := hs
    have hn := hw y hy
    rw [Nat.cast_zero,zero_mul] at hn
    exact (not_lt_of_ge (sq_nonneg _) hn).elim
  | succ s ih =>
    by_cases htms : Stable P S τ
    · exact ⟨S,Subset.rfl,hs,mul_le_of_le_one_left (by positivity)
        (pow_le_one₀ ht.le ht'),htms⟩
    obtain ⟨T,hts,htc,z,hz⟩ := h.split w S htms
    have htn : T.Nonempty := card_pos.mp (Nat.cast_pos.mp
      ((show 0 ≤ τ*S.card by positivity).trans_lt htc))
    have hv (y : Y) (hy : y ∈ T) : ‖v y - z‖^2 < (s:ℝ) * ((δ/2)^2*N) := by
      have hh := hw y (hts hy)
      rw [Nat.cast_succ] at hh
      linarith only [hh,hz y hy]
    obtain ⟨W,hw',hwn,hwc,hst⟩ := ih T htn z hv
    refine ⟨W,hw'.trans hts,hwn,?_,hst⟩
    rw [pow_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left htc.le (by positivity)).trans hwc

theorem terminal (h : Gap P u v N δ) (ht : 0 < τ) (ht' : τ ≤ 1)
    (S : Finset Y) (hs : S.Nonempty) :
    ∃ W ⊆ S, W.Nonempty ∧ τ^(rounds δ) * S.card ≤ (W.card:ℝ) ∧ Stable P W τ := by
  refine h.terminal_aux ht ht' _ S hs 0 (fun y _ => ?_)
  rw [sub_zero]
  refine (h.right y).trans_lt ?_
  have hr : 1 < (rounds δ:ℝ) * (δ/2)^2 := by linarith only [rounds_bound h.dpos]
  rw [← mul_assoc]
  exact lt_mul_of_one_lt_left h.pos hr

end Gap
end LogRank.Fractional.Margin
