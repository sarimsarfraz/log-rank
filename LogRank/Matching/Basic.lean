module
public import LogRank.Matching.Spec

/-! Counting incidences and checking the odd-cut inequalities. -/
@[expose] public section
noncomputable section
namespace LogRank.Matching
open Finset Module
open scoped Classical

variable {V E X Y I : Type}

variable [Fintype E] {G : Network V E} {M R : Finset E} {S T : Finset V} {x y : E → ℝ}

@[simp] lemma mem_incident {e : E} {v : V} : e ∈ incident G v ↔ v ∈ G.ends e := by
  simp [incident]

@[simp] lemma mem_cut {e : E} : e ∈ cut G S ↔ ((G.ends e) ∩ S).card = 1 := by
  simp [cut]

omit [Fintype E] in
lemma vec_sum (M R : Finset E) : ∑ e ∈ R, vec M e = ((M ∩ R).card : ℝ) := by
  simp [vec,inter_comm]

lemma incidence (G : Network V E) (M : Finset E) (S : Finset V) :
    ∑ v ∈ S, (M ∩ incident G v).card = ∑ e ∈ M, (G.ends e ∩ S).card := by
  calc
    _ = ∑ v ∈ S, ∑ e ∈ M, if v ∈ G.ends e then 1 else 0 := by
      apply sum_congr rfl
      intro v _
      rw [sum_boole,Nat.cast_id]
      congr 1
      ext e
      simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro e _
      rw [sum_boole,Nat.cast_id,filter_mem_eq_inter,inter_comm]

lemma IsPerfect.count (h : IsPerfect G M) (S : Finset V) :
    S.card = ∑ e ∈ M, (G.ends e ∩ S).card := by
  rw [← incidence]
  unfold IsPerfect at h
  simp [h]

lemma IsPerfect.cut_count (h : IsPerfect G M) (S : Finset V) :
    S.card = (M ∩ cut G S).card + 2 * (M.filter fun e => (G.ends e ∩ S).card = 2).card := by
  have hc (p : E → Prop) [DecidablePred p] : (M.filter p).card = ∑ e ∈ M, if p e then 1 else 0 := by
    rw [sum_boole,Nat.cast_id]
  rw [h.count S,← filter_mem_eq_inter,hc,hc,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  simp only [mem_cut]
  have hi := card_le_card (show G.ends e ∩ S ⊆ G.ends e from inter_subset_left)
  rw [G.two] at hi
  split_ifs <;> omega

lemma IsPerfect.cut_odd (h : IsPerfect G M) (hs : Odd S.card) : Odd (M ∩ cut G S).card := by
  rw [Nat.odd_iff] at hs ⊢
  have := h.cut_count S
  omega

lemma IsPerfect.cut_one (h : IsPerfect G M) (hs : Odd S.card)
    (hl : (M ∩ cut G S).card ≤ 2) : (M ∩ cut G S).card = 1 := by
  have := Nat.odd_iff.mp (h.cut_odd hs)
  omega

theorem IsPerfect.admissible (h : IsPerfect G M) : Admissible G (vec M) := by
  refine ⟨fun e => ?_,fun v => ?_,fun S hs => ?_⟩
  · unfold vec
    split <;> norm_num
  · rw [vec_sum,h,Nat.cast_one]
  rw [vec_sum]
  have := Nat.odd_iff.mp (h.cut_odd hs)
  exact_mod_cast (by omega : 1 ≤ (M ∩ cut G S).card)

lemma perfect_of_vec (h : Admissible G (vec M)) : IsPerfect G M := by
  intro v
  have hh := h.degree v
  rw [vec_sum] at hh
  exact_mod_cast hh

end LogRank.Matching
