module
public import LogRank.LocalRecord.Outside
public import LogRank.MarkedRows.Duplication

/-!
# A common completion

Append the other sample's hidden inputs. Seeing only the marked
input graph leaves these draws fresh, so the original decoder
controls the enlarged complement.
-/
@[expose] public section
noncomputable section
namespace LogRank.LocalRecord
open Entropy Entropy.Law Finset Real Heat
open Stretched (prob_or prob_mono_on prob_push prob_union_le absorb_exp)
open scoped Classical
open MonoidRows
open MarkedRows (graph)
variable {M I : Type} [Fintype M] [AddCommMonoid M] [Fintype I] [DecidableEq I]
    (μ : Law M) (S : Finset I)

variable {μ} {d D : ℕ} {K L : ℝ} {Good : M → Prop}

def tailLength (S : Finset I) := Fintype.card I - 1 + Sᶜ.card

theorem adjoin (μ : Law M) (j : I) (P : M → M → Prop) :
    (copies (draw μ I) (seen S)).prob (fun z => P (z.1.2 j)
      (rest z.1.2 j + remaining S z.2)) =
      μ.E (fun a => (MonoidHeat.walk μ (tailLength S)).prob (P a)) := by
  rw [prob_E]
  let f (a w : M) : ℝ := if P a w then 1 else 0
  refine (E_outside μ S (fun t z => f (t.2 j) (rest t.2 j + z))).trans ?_
  let g (a w : M) := (MonoidHeat.walk μ Sᶜ.card).E fun z => f a (w+z)
  rw [E_right μ (fun y => g (y j) (rest y j)),E_one_rest μ j g]
  exact μ.E_congr fun a _ => by rw [prob_E,tailLength,MonoidHeat.E_walk_add]

def works (Good : M → Prop) (dec : M → M → M) (j : I) (x y : Sample I M) : Prop :=
  let a := x.2 j
  let w := rest x.2 j + remaining S y
  Good (a+w) ∧ dec a (a+w) = w

theorem works_often (h : MarkedRows.Scale d D (Fintype.card I) K L) (j : I)
    (hd : Decoder μ K) (hg : RareBad μ K Good) :
    ∃ dec : M → M → M, (copies (draw μ I) (seen S)).prob
      (fun z => ¬ works S Good dec j z.1 z.2) ≤ 2 * K ^ (-(8:ℝ)) := by
  have hu : tailLength S + 1 ≤ Fintype.card I + Fintype.card I := by
    have hh := h.n_two
    have ht : Sᶜ.card ≤ Fintype.card I := card_le_univ _
    unfold tailLength
    omega
  have hm : ((tailLength S + 1:ℕ):ℝ) ≤ K^2 := by
    refine (Nat.cast_le.mpr hu).trans ?_
    rw [Nat.cast_add]
    have hh : (2:ℝ) ≤ Fintype.card I := by exact_mod_cast h.n_two
    nlinarith only [hh,h.nK]
  obtain ⟨dec,hdec⟩ := hd (tailLength S) ((Nat.cast_le.mpr (Nat.le_succ _)).trans hm)
  refine ⟨dec,?_⟩
  have he := MarkedRows.rare_cost h hg (tailLength S + 1)
    (hm.trans (pow_le_pow_right₀ h.hk (by decide)))
  rw [walk_prob] at he
  have h₁ := (adjoin S μ j (fun a w => ¬ Good (a+w))).le.trans he
  have h₂ := (adjoin S μ j (fun a w => dec a (a+w) ≠ w)).le.trans hdec
  rw [two_mul]
  refine le_trans (Law.prob_mono _ ?_) ((prob_or _ _ _).trans (add_le_add h₁ h₂))
  intro z hz
  exact or_iff_not_imp_left.mpr fun hn ht => hz ⟨not_not.mp hn,ht⟩

end LogRank.LocalRecord
