module
public import LogRank.Fractional.Sparse.Cut

/-!
# Families of cuts

The number of proper cuts never increases upon restriction and drops
after resolving one of the cuts. If none of them has small index,
their union is sparse in the current group.
-/
@[expose] public section
noncomputable section
namespace LogRank.Fractional.Frame
open Finset Real
open scoped Classical

variable {G L H U I : Type} [Group G] [Group L] [Group H] [Group U]

def cutters (C : Frame G L) (D : I → Frame G H) (T : Finset I) :=
  T.filter fun i => C.Proper (D i)

variable {C : Frame G L} {F : Frame G U} {D : I → Frame G H} {T : Finset I}

lemma Inside.cutters_subset (h : F.Inside C) (D : I → Frame G H) (T : Finset I) :
    F.cutters D T ⊆ C.cutters D T := by
  intro i hi
  obtain ⟨ht,hp⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨ht,hp.ancestor h⟩

lemma cutters_lt {i : I} (hi : i ∈ C.cutters D T) (w : L) :
    ((C.sub (C.kernel (D i)) w 1).cutters D T).card < (C.cutters D T).card := by
  apply card_lt_card
  refine ⟨(C.sub_inside _ _ _).cutters_subset _ _,fun hn => ?_⟩
  exact C.resolved (D i) w (mem_filter.mp (hn hi)).2

variable [Fintype L]

def exceptions (C : Frame G L) (D : I → Frame G H) (T : Finset I) :=
  (C.cutters D T).biUnion fun i => C.cut (D i)

lemma containing {i : I} {z : L} (hi : i ∈ T) (hz : z ∉ C.exceptions D T)
    (hm : C.Meets (D i) z) : C.Inside (D i) := by
  by_contra h
  exact hz (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,⟨z,hm⟩,h⟩,(C.mem_cut _ _).mpr hm⟩)

lemma exceptional {z : L} (hz : z ∈ C.exceptions D T) :
    ∃ i ∈ C.cutters D T, C.Meets (D i) z := by
  obtain ⟨i,hi,hz'⟩ := mem_biUnion.mp hz
  exact ⟨i,hi,(C.mem_cut _ _).mp hz'⟩

lemma few_exceptions {s : ℕ} {τ : ℝ} (hs : 1 ≤ s) (ht : T.card ≤ s) (hp : 0 < τ)
    (hb : ∀ i ∈ C.cutters D T, ⌈(s:ℝ)/τ⌉₊ < (C.kernel (D i)).index) :
    ((C.exceptions D T).card:ℝ) ≤ τ * Fintype.card L := by
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  have h₁ (i : I) (hi : i ∈ C.cutters D T) :
      ((C.cut (D i)).card:ℝ) ≤ τ * Fintype.card L / s := by
    have he := (show Proper C (D i) from (mem_filter.mp hi).2).card
    have he' : ((C.cut (D i)).card:ℝ) * (C.kernel (D i)).index = Fintype.card L :=
      by exact_mod_cast he
    have hx := (Nat.le_ceil ((s:ℝ)/τ)).trans (Nat.cast_le.mpr (hb _ hi).le)
    rw [div_le_iff₀ hp] at hx
    rw [le_div_iff₀ hs',← he']
    exact (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)).trans_eq (by ring)
  have h₂ : ((C.cutters D T).card:ℝ) ≤ s :=
    Nat.cast_le.mpr ((card_filter_le _ _).trans ht)
  have h₃ : (C.exceptions D T).card ≤ ∑ i ∈ C.cutters D T, (C.cut (D i)).card :=
    card_biUnion_le
  refine (Nat.cast_le.mpr h₃).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum h₁).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans_eq (mul_div_cancel₀ _ hs'.ne')

end LogRank.Fractional.Frame
