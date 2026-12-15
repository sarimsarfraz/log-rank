module
public import LogRank.PPTSim.Cells

/-! Cell probabilities, Shannon entropy and averaging over a partition. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Sim
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X Y I J K L : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Fintype K] [Fintype L]


lemma flat_mean {S : Finset X} (hs : S.Nonempty) (ρ : X → State I) :
    (mean (flat S hs) ρ).A = (1/(S.card:ℝ)) • ∑ x ∈ S, (ρ x).A := by
  simp only [mean,flat,ite_smul,zero_smul,← sum_filter,filter_mem_eq_inter,univ_inter,
    Finset.smul_sum]

namespace Cells
variable {S : Finset X} {f : X → Y → Bool} (c : Cells f S)
omit [Fintype Y]

omit [Fintype X] in
lemma adds : ∑ i, ((c.cell i).card : ℝ) = S.card := by
  simpa using c.sums (fun _ => (1:ℝ))

def law (hs : S.Nonempty) : Law c.I where
  mass i := (c.cell i).card / (S.card:ℝ)
  nn i := by positivity
  total := by
    rw [← sum_div,c.adds,div_self (card_pos_real hs).ne']

omit [Fintype X] in
lemma law_le (hs : S.Nonempty) (hn : 1 < S.card) (i : c.I) : c.law hs i ≤ 1/2 := by
  have h : 2*(c.cell i).card ≤ S.card := (c.small i).trans (max_le hn le_rfl)
  change ((c.cell i).card:ℝ) / (S.card:ℝ) ≤ 1/2
  rw [div_le_div_iff₀ (card_pos_real hs) (by norm_num),one_mul,mul_comm]
  exact_mod_cast h

omit [Fintype X] in
lemma strict (hn : 1 < S.card) (i : c.I) : c.cell i ⊂ S := by
  have h : 2*(c.cell i).card ≤ S.card := (c.small i).trans (max_le hn le_rfl)
  exact ⟨c.inside i,fun hc => by have := card_le_card hc; omega⟩

omit [Fintype X] in
lemma entropy (hs : S.Nonempty) :
    (c.law hs).H = log S.card - (c.law hs).E (fun i => log (c.cell i).card) := by
  have hl (i : c.I) : log (c.law hs i) = log (c.cell i).card - log S.card :=
    log_div (card_pos_real (c.each i)).ne' (card_pos_real hs).ne'
  rw [Law.H]
  simp only [hl,Law.E_sub,Law.E_const,neg_sub]

def messages (ρ : X → State I) (i : c.I) := mean (flat (c.cell i) (c.each i)) ρ

lemma average (hs : S.Nonempty) (ρ : X → State I) :
    mean (c.law hs) (c.messages ρ) = mean (flat S hs) ρ := by
  apply state_ext
  rw [flat_mean,← c.sums (fun x => (ρ x).A),Finset.smul_sum]
  exact sum_congr rfl fun i _ => by
    rw [messages,flat_mean,smul_smul]
    congr 1
    change ((c.cell i).card:ℝ) / (S.card:ℝ) * _ = _
    have h := card_pos_real (c.each i)
    field_simp

end Cells

end LogRank.PPT.Sim
