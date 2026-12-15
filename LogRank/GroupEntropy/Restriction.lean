module

public import LogRank.GroupEntropy.Products

/-!
# Structural assumptions for restrictions

B lists labels whose kernels have been intersected. In a character table
the tag is restriction of a character to that subgroup and a label is
good when it still has its full image. The two product requirements below
will be derived from matrix and character identities.
-/

@[expose] public section
noncomputable section

namespace LogRank.GroupEntropy

open Entropy Entropy.Law Finset Real
open scoped Classical

/-- The restriction rules for a commutative probability convolution. -/
structure Restrictions (A T : Type) [Fintype A] [Fusion A] where
  tag : Finset A → A → T
  good : Finset A → A → Prop
  coarsen : ∀ {B D}, B ⊆ D → ∀ {a b}, tag B a = tag B b → tag D a = tag D b
  trivial : ∀ B, good B Fusion.unit
  extend : ∀ B x a z, good B x → good (insert x B) a → 0 < Fusion.kernel x a z → good B z
  recover : ∀ B x y a b z,
    good (insert x (insert y B)) a → good (insert x (insert y B)) b →
    0 < Fusion.kernel x a z → 0 < Fusion.kernel y b z →
    tag (insert x (insert y B)) a = tag (insert x (insert y B)) b ∧
      (tag B a = tag B b → tag B x = tag B y)

variable {A T : Type} [Fintype A]

/-- Failure probability of a predicate. -/
def fail (p : Law A) (P : A → Prop) : ℝ := p.E fun a => if P a then 0 else 1

theorem fail_nn (p : Law A) (P : A → Prop) : 0 ≤ fail p P :=
  p.E_nonneg fun _ => by split <;> simp

theorem fail_le (p : Law A) (P : A → Prop) : fail p P ≤ 1 :=
  p.E_le_of_forall_le fun _ _ => by split <;> simp

theorem fail_mem_eq (p : Law A) (S F : Finset A) (hs : ∀ x, 0 < p x → x ∈ S) :
    fail p (· ∈ F) = ∑ x ∈ S \ F, p x := by
  calc
    _ = p.E (fun x => if x ∈ S \ F then 1 else 0) := by
      refine p.E_congr fun x hx => ?_
      simp [hs x hx]
    _ = _ := by simp only [E,mul_ite,mul_one,mul_zero,sum_ite_mem,univ_inter]

theorem fail_and (p : Law A) (P Q : A → Prop) :
    fail p (fun x => P x ∧ Q x) ≤ fail p P + fail p Q := by
  unfold fail
  rw [← E_add]
  refine p.E_mono fun x _ => ?_
  by_cases hp : P x <;> by_cases hq : Q x <;> simp [hp,hq]

namespace Restrictions

variable [Fusion A] (R : Restrictions A T)

/-- For each intersection of at most K kernels, retain good labels with
pairwise distinct restrictions at cost at most η in the given weight. -/
def NoFold (μ : A → ℝ) (S : Finset A) (K η : ℝ) : Prop :=
  ∀ B ⊆ S, (B.card : ℝ) ≤ K →
    ∃ F ⊆ S, (∀ x ∈ F, R.good B x) ∧ Set.InjOn (R.tag B) F ∧ (∑ x ∈ S \ F, μ x) ≤ η

variable {R} {μ : A → ℝ} {p : Law A} {S : Finset A} {K C η : ℝ}

theorem NoFold.dom (h : R.NoFold μ S K η) (hC : 0 ≤ C)
    (hdom : ∀ x, p x ≤ C * μ x) : R.NoFold p S K (C * η) := by
  intro B hB hBK
  obtain ⟨F,hF,hg,hi,hm⟩ := h B hB hBK
  refine ⟨F,hF,hg,hi,?_⟩
  exact (sum_le_sum (fun x _ => hdom x)).trans
    (by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hm hC)

/-- Failure of preservation of the full image costs at most η per factor. -/
theorem NoFold.pow_fail (h : R.NoFold p S K η) (hη : 0 ≤ η)
    (hs : ∀ x, 0 < p x → x ∈ S) (t : ℕ)
    (B : Finset A) (hB : B ⊆ S) (hBK : (B.card : ℝ) + t ≤ K) :
    fail (p^t) (R.good B) ≤ t * η := by
  induction t generalizing B with
  | zero => simp [fail,one_eq_atom,R.trivial]
  | succ t ih =>
    obtain ⟨F,hFS,hg,_,hm⟩ := h B hB (by push_cast at hBK; linarith)
    have hstep (x : A) (hx : 0 < p x) :
        (p^t).E (fun a => fail (Fusion.kernel x a) (R.good B)) ≤
        (if x ∈ F then 0 else 1) + t * η := by
      by_cases hF : x ∈ F
      · rw [ite_eq_left hF,zero_add]
        have hcost : ((insert x B).card : ℝ) + t ≤ K := by
          have hle : ((insert x B).card : ℝ) ≤ B.card + 1 := by
            exact_mod_cast card_insert_le x B
          push_cast at hBK
          linarith
        refine le_trans ?_ (ih _ (insert_subset (hs x hx) hB) hcost)
        refine E_mono _ fun a _ => ?_
        split
        next ha =>
          refine E_le_of_forall_le _ fun z hz => ?_
          rw [ite_eq_left (R.extend B x a z (hg x hF) ha hz)]
        exact fail_le _ _
      rw [ite_eq_right hF]
      exact (E_le_of_forall_le _ (fun _ _ => fail_le _ _)).trans
        (le_add_of_nonneg_right (by positivity))
    rw [fail,pow_succ',E_mul,Nat.cast_succ]
    refine (p.E_mono hstep).trans ?_
    rw [E_add,E_const]
    have hfail : fail p (· ∈ F) ≤ η := (fail_mem_eq p S F hs).trans_le hm
    rw [add_mul,one_mul,add_comm (_ * η)]
    refine add_le_add_left (le_trans ?_ hfail) _
    refine p.E_mono fun x _ => ?_
    by_cases h : x ∈ F <;> simp [h]

end Restrictions
end LogRank.GroupEntropy
