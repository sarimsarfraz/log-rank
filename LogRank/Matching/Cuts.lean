module
public import LogRank.Matching.Descent

/-! Edgewise submodularity, complementary odd cuts and support transfer. -/
@[expose] public section
noncomputable section
namespace LogRank.Matching
open Finset Module
open scoped Classical

variable {V E X Y I : Type}

variable [Fintype E] {G : Network V E} {M R : Finset E} {S T : Finset V} {x y : E → ℝ}

lemma crosses {e : E} {u v : V} (hu : u ≠ v) (he : G.ends e = {u,v}) (S : Finset V) :
    e ∈ cut G S ↔ ¬ (u ∈ S ↔ v ∈ S) := by
  rw [mem_cut,he,← filter_mem_eq_inter]
  by_cases h : u ∈ S <;> by_cases h' : v ∈ S <;> simp [filter_insert,filter_singleton,h,h',hu]

lemma cut_singleton (G : Network V E) (v : V) : cut G {v} = incident G v := by
  ext e
  obtain ⟨a,b,h,he⟩ := card_eq_two.mp (G.two e)
  rw [crosses h he,mem_incident,he]
  simp only [mem_singleton,mem_insert]
  grind

def uncross (G : Network V E) (S T : Finset V) (e : E) : ℝ :=
  (vec (cut G S) e + vec (cut G T) e) -
    (vec (cut G (S ∩ T)) e + vec (cut G (S ∪ T)) e)

lemma uncross_nonneg (G : Network V E) (S T : Finset V) (e : E) :
    0 ≤ uncross G S T e := by
  obtain ⟨a,b,h,he⟩ := card_eq_two.mp (G.two e)
  simp only [uncross,vec,crosses h he,mem_inter,mem_union]
  by_cases h₁ : a ∈ S <;> by_cases h₂ : b ∈ S <;> by_cases h₃ : a ∈ T <;>
    by_cases h₄ : b ∈ T <;> norm_num [h₁,h₂,h₃,h₄]

def weight (G : Network V E) (x : E → ℝ) (S : Finset V) : ℝ := ∑ e ∈ cut G S, x e

lemma sum_vec (x : E → ℝ) (R : Finset E) :
    ∑ e, x e * vec R e = ∑ e ∈ R, x e := by
  simp [vec]

lemma uncross_sum (G : Network V E) (S T : Finset V) (x : E → ℝ) :
    ∑ e, x e * uncross G S T e =
      weight G x S + weight G x T - (weight G x (S ∩ T) + weight G x (S ∪ T)) := by
  simp only [uncross,mul_sub,mul_add,sum_add_distrib,sum_sub_distrib,sum_vec,weight]

variable [Fintype V]

lemma cut_compl (G : Network V E) (S : Finset V) : cut G Sᶜ = cut G S := by
  ext e
  obtain ⟨a,b,h,he⟩ := card_eq_two.mp (G.two e)
  rw [crosses h he,crosses h he,mem_compl,mem_compl]
  tauto

lemma cut_univ (G : Network V E) : cut G univ = ∅ := by
  ext e
  simp [G.two]

lemma Admissible.even (h : Admissible G x) : Even (Fintype.card V) := by
  apply Nat.not_odd_iff_even.mp
  intro ho
  have hh := h.odd univ (by simpa)
  norm_num [cut_univ] at hh

lemma odd_compl (hv : Even (Fintype.card V)) (hs : Odd S.card) : Odd Sᶜ.card := by
  have hh := card_le_univ S
  rw [Nat.even_iff] at hv
  rw [Nat.odd_iff] at hs ⊢
  rw [card_compl]
  omega

end LogRank.Matching
