module

public import LogRank.MixedSampling.Core

/-!
# Deterministic choice from adaptively weighted samples
-/

@[expose] public section
noncomputable section
namespace LogRank.MixedSampling
open Finset
open scoped Classical

variable {I : Type} [DecidableEq I]

def Choices (S : Finset (Finset I)) (d : ℕ) (Good : List (Finset I) → Prop) : Prop :=
  ∀ L, Good L → L.length < t d →
    ∃ (B : Finset (Finset I)) (w : Finset I → ℕ) (a : Finset I → Finset I),
      0 < ∑ u ∈ B, w u ∧
      (∀ u ∈ B, a u ∈ S ∧ a u ⊆ u ∧ Good (a u :: L)) ∧
      (∀ D, Difference S (t d) D → M d * (∑ u ∈ B with D ⊆ u, w u) ≤ ∑ u ∈ B, w u)

theorem weight_step (B : Finset (Finset I)) (w : Finset I → ℕ) (a : Finset I → Finset I)
    (L : List (Finset I)) (D : Finset I) (m : ℕ)
    (ha : ∀ u ∈ B, a u ⊆ u)
    (hs : m * (∑ u ∈ B with (evolve D L).1 ⊆ u, w u) ≤ ∑ u ∈ B, w u) :
    ∑ u ∈ B, w u * (m * weight (a u :: L) D) ≤
      ∑ u ∈ B, w u * ((m+1) * weight L D) := by
  let W := weight L D
  let R := (evolve D L).1
  calc
    _ ≤ ∑ u ∈ B, (w u * m * W + if R ⊆ u then w u * (m * W) else 0) := by
      apply sum_le_sum
      intro u hu
      rw [weight_cons]
      by_cases h : R ⊆ a u
      · rw [ite_eq_left h,ite_eq_left (h.trans (ha u hu))]
        unfold W
        exact le_of_eq (by ring)
      · rw [ite_eq_right h, add_zero, ← mul_assoc]
        exact Nat.le_add_right _ _
    _ = (∑ u ∈ B, w u) * m * W + (m * (∑ u ∈ B with R ⊆ u, w u)) * W := by
      rw [sum_add_distrib, ← sum_filter, ← sum_mul, ← sum_mul, ← sum_mul]
      ring
    _ ≤ (∑ u ∈ B, w u) * m * W + (∑ u ∈ B, w u) * W :=
      Nat.add_le_add_left (Nat.mul_le_mul_right W hs) _
    _ = _ := by rw [← sum_mul]; unfold W; ring

theorem weighted_choice {J : Type} (B : Finset J) (w f : J → ℕ) (N : ℕ)
    (hw : 0 < ∑ u ∈ B, w u)
    (h : ∑ u ∈ B, w u * f u ≤ ∑ u ∈ B, w u * N) :
    ∃ u ∈ B, f u ≤ N := by
  by_contra! hh
  obtain ⟨u,hu,hw⟩ := exists_ne_zero_of_sum_ne_zero hw.ne'
  exact h.not_gt (sum_lt_sum (fun v hv => Nat.mul_le_mul_left _ (hh v hv).le)
    ⟨u,hu,Nat.mul_lt_mul_of_pos_left (hh u hu) (Nat.pos_of_ne_zero hw)⟩)

theorem greedy_step {S : Finset (Finset I)} {d : ℕ} {Good : List (Finset I) → Prop}
    (hc : Choices S d Good) {L : List (Finset I)} (hL : ∀ A ∈ L, A ∈ S)
    (hg : Good L) (hl : L.length < t d) :
    ∃ A ∈ S, Good (A :: L) ∧ M d * potential S (A :: L) ≤ (M d + 1) * potential S L := by
  obtain ⟨B,w,a,hw,ha,hs⟩ := hc L hg hl
  have h : ∑ u ∈ B, w u * (M d * potential S (a u :: L)) ≤
      ∑ u ∈ B, w u * ((M d+1) * potential S L) := by
    simp only [potential,mul_sum]
    rw [sum_comm, sum_comm (s := B)]
    refine sum_le_sum fun D hD => weight_step B w a L D (M d) (fun u hu => (ha u hu).2.1)
      (hs _ ((evolve_difference hD L hL).mono hl))
  obtain ⟨u,hu,he⟩ := weighted_choice B w _ _ hw h
  exact ⟨a u,(ha u hu).1,(ha u hu).2.2,he⟩

/-- A deterministic path with controlled exponential potential. No independence
or predetermined sequence of pools of choices is required. -/
theorem greedy_path {S : Finset (Finset I)} {d : ℕ} {Good : List (Finset I) → Prop}
    (hc : Choices S d Good) (h0 : Good []) (n : ℕ) (hn : n ≤ t d) :
    ∃ L : List (Finset I), Good L ∧ L.length = n ∧ (∀ A ∈ L, A ∈ S) ∧
      (M d)^n * potential S L ≤ (M d+1)^n * (seeds S).card := by
  induction n with
  | zero => exact ⟨[],h0,rfl,by simp,by simp [potential,weight,evolve]⟩
  | succ n ih =>
    obtain ⟨L,hg,hl,hL,h⟩ := ih (Nat.le_of_succ_le hn)
    obtain ⟨A,hA,hg',he⟩ := greedy_step hc hL hg (by omega)
    refine ⟨A :: L,hg',by simp [hl],List.forall_mem_cons.mpr ⟨hA,hL⟩,?_⟩
    calc
      _ = (M d)^n * (M d * potential S (A :: L)) := by rw [pow_succ,mul_assoc]
      _ ≤ (M d)^n * ((M d + 1) * potential S L) := Nat.mul_le_mul_left _ he
      _ = (M d + 1) * ((M d)^n * potential S L) := by ring
      _ ≤ (M d + 1) * ((M d+1)^n * (seeds S).card) := Nat.mul_le_mul_left _ h
      _ = _ := by rw [pow_succ]; ring

#print axioms greedy_path

end LogRank.MixedSampling
