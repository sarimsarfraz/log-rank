module
public import LogRank.IteratedTrace.Prune
public import LogRank.IteratedTrace.Choice

/-! Trade communication for a reduction in residual rank. -/
@[expose] public section
noncomputable section
namespace LogRank.IteratedTrace
open Finset Ordered Module
open scoped Classical

variable {X Y Z I : Type} {S A U B R : Finset X} {T Q : Finset Y}
  {a b c d e h k l m n p q r t u : ℕ}

variable {V W : Space X} {f g : X → ℝ} {D : I → Finset X} {F : X → Y → ℝ}

open Trace
variable [Fintype X] [Fintype I] [NeZero k]

lemma charge_le (k N t h c : ℕ) : c ≤ charge k N t h c := by
  unfold charge
  omega

theorem solve (hf : Finish F r c) (hq : 1 ≤ q) (h t : ℕ) :
    Solves D k F q r h t (charge k (Fintype.card I) t h c) := by
  induction h generalizing t with
  | zero =>
    intro V S T hp hs
    have hh := hs.2
    rw [pow_zero,one_mul] at hh
    exact (hf S T (hp.rank.trans (Nat.le_of_lt_succ hh))).mono (charge_le ..)
  | succ h ih =>
    induction t with
    | zero =>
      intro V S T hp hs
      have hh := hs.1.zero
      exact (hf S T (hp.rank.trans (hh.le.trans (Nat.zero_le _)))).mono (charge_le ..)
    | succ t ip =>
      intro V S T hp hs
      obtain ⟨A,ha,hh,U,hu,hr,he⟩ := prune D (Low V S (k*q)) univ S
      rw [card_univ] at hu
      have hcard : U.card ≤ 2^logs (Fintype.card I) := hu.trans (lt_logs _)
      have hall : Cover S (2^logs (Fintype.card I))
          (fun R => R ⊆ S ∧ (Low V S (k*q) R ∨ R = A)) := ⟨U,hcard,hr,he⟩
      rw [← low_charge]
      apply hall.alice
      rintro R ⟨hR,hl|rfl⟩
      · exact ip (hp.restrict hR Subset.rfl)
          ⟨hs.1.next hl,lt_of_le_of_lt (dim_mono _ hR) hs.2⟩
      apply (high hp hs hq ha (fun i => hh i (mem_univ _)) (ih (t+1))).mono
      rw [← low_charge,← high_charge]
      exact le_of_eq (by ring)

def cost (k N q d h c : ℕ) := charge k N (k*q*logs d) h c

theorem reduction (hp : Ready D k F h S T V) (hd : dim V S ≤ d)
    (hf : Finish F r c) (hq : 1 ≤ q) (hm : 2 ≤ k*q)
    (hr : d < q^h*(r+1)) :
    BobOn F S T (cost k (Fintype.card I) q d h c) :=
  solve hf hq _ _ hp ⟨fuel hm hd,lt_of_le_of_lt hd hr⟩

end LogRank.IteratedTrace
