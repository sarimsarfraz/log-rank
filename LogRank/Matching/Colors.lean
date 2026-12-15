module
public import LogRank.Matching.Polytope

/-! A tight cut in a three-edge-colored cubic network has exactly three edges. -/
@[expose] public section
noncomputable section
namespace LogRank.Matching
open Finset Module
open scoped Classical

variable {V E X Y I : Type}

namespace Contract

variable [Fintype E] {G : Network V E} {S T : Finset V} {x y : E → ℝ} {M : Finset E}

def Tight (G : Network V E) (S : Finset V) : Prop :=
  ∀ M, IsPerfect G M → (M ∩ cut G S).card = 1

lemma three (hc : Cubic G) (hs : Tight G S) : (cut G S).card = 3 := by
  obtain ⟨hd,P,hp,ha⟩ := hc
  let n (e : E) := ∑ i, vec (P i) e
  have tally (R : Finset E) (h : ∀ i, (P i ∩ R).card = 1) : ∑ e ∈ R, n e = 3 := by
    unfold n
    rw [sum_comm]
    simp [vec_sum,h]
  have he (e : E) : 1 ≤ n e := by
    obtain ⟨i,hi⟩ := ha e
    have hn : ∀ j ∈ univ, 0 ≤ vec (P j) e := fun j _ => (hp j).admissible.nonneg _
    exact le_trans (le_of_eq (show 1 = vec (P i) e by simp [vec,hi]))
      (single_le_sum hn (mem_univ i))
  have hu (e : E) : 1 = n e := by
    obtain ⟨v,hv⟩ := edge_exists G e
    refine (sum_eq_sum_iff_of_le (s := incident G v) (fun j _ => he j)).mp ?_ e hv
    rw [tally _ (fun i => hp i v)]
    simp [hd]
  have hf := tally (cut G S) (fun i => hs _ (hp i))
  simp only [← hu,sum_const,nsmul_eq_mul,mul_one] at hf
  exact_mod_cast hf

variable [Fintype V]

lemma Tight.compl (hs : Tight G S) : Tight G Sᶜ := by
  intro M hM
  rw [cut_compl]
  exact hs M hM

theorem cubic (hc : Cubic G) (hs : Tight G S) : Cubic (net G S) := by
  have hg := three hc hs
  obtain ⟨hd,P,hp,ha⟩ := hc
  refine ⟨?_,fun i => part G S (P i),fun i => perfect_part (hp i) (hs _ (hp i)),?_⟩
  · rintro (_|v)
    · simpa using (port_part G S univ).trans (by simpa using hg)
    simpa using (degree_part G S univ v).trans (by simpa using hd v.val)
  intro e
  obtain ⟨i,hi⟩ := ha e.val
  exact ⟨i,mem_part.mpr hi⟩

omit [Fintype V] in
lemma selected {e : E} (hm : IsPerfect G M) (hs : Tight G S)
    (he : e ∈ cut G S) (he' : e ∈ M) :
    boundary (part G S M) = {e} := by
  obtain ⟨a,ha⟩ := card_eq_one.mp (hs _ hm)
  have hh := mem_inter.mpr ⟨he',he⟩
  rw [ha,mem_singleton] at hh
  rw [boundary_part,ha,hh]

lemma fill (hc : Cubic G) (hs : Tight G S) {e : E} (he : e ∈ cut G S) :
    ∃ N : Finset (Edge G S), IsPerfect (net G S) N ∧ boundary N = {e} := by
  obtain ⟨_,P,hp,ha⟩ := hc
  obtain ⟨i,hi⟩ := ha e
  exact ⟨part G S (P i),perfect_part (hp i) (hs _ (hp i)),selected (hp i) hs he hi⟩

end Contract

end LogRank.Matching
