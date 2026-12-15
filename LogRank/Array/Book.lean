module
public import LogRank.Array.Tests
public import LogRank.Array.Stable
public import LogRank.MarkedRows.PairList
/-! Scalar arrays with complex phases, indexed by an arbitrary finite abelian group. -/
@[expose] public section
noncomputable section
namespace LogRank.Scalar
open Entropy Entropy.Law MonoidTest Finset Real
open scoped Classical ComplexConjugate

variable {A I : Type} [Fintype A] [AddCommGroup A] [Fintype I] [DecidableEq I]
  {p μ : Law A} {σ : A → ℂ} {d D n : ℕ} {K L : ℝ}

open BalanceBook MarkedRows
variable {B : A → Finset (A × A)}

def residualSum (p : Law A) (σ : A → ℂ) : ℝ :=
  ∑ a, ‖convSq (fun b => (p b:ℂ) * σ b) a‖

theorem residual_bound (hu : ∀ a, ‖σ a‖ = 1)
    (hs : ∀ a, ∀ i ∈ B a, i.1+i.2 = a) (p : Law A) :
    (∑ a, size (mix (test σ) (p.pair p) (B a))) ≤
      residualSum p σ + (p.pair p).prob (fun i => i ∉ B (i.1+i.2)) := by
  let t (i : A × A) := i.1+i.2
  let C a := (univ.filter (fun i : A × A => i.1+i.2 = a)) \ B a
  have hh (a) : size (mix (test σ) (p.pair p) (B a)) ≤
      ‖convSq (fun b => (p b:ℂ) * σ b) a‖ + ∑ i ∈ C a, p.pair p i := by
    rw [← tone_size a,← mix_eq]
    refine (remove (p.pair p) _ (s := B a) (T := univ.filter (fun i => i.1+i.2 = a))
      (fun i hi => mem_filter.mpr ⟨mem_univ _,hs a i hi⟩)
      (fun i _ _ => test_size hu i)).trans_eq ?_
    refine congrArg₂ (· + ·) rfl ?_
    refine sum_congr ?_ (fun _ _ => rfl)
    ext i
    simp [C]
  refine (sum_le_sum fun a _ => hh a).trans_eq ?_
  rw [sum_add_distrib,summing t C (fun a i hi => (mem_filter.mp (mem_sdiff.mp hi).1).2),prob]
  exact congrArg (_ + ·) (sum_congr rfl fun i _ => by
    by_cases hi : i ∈ B (t i) <;> simp [C,t] at hi ⊢)

structure Lists (μ : Law A) (σ : A → ℂ) (D : ℕ) (L : ℝ) (B : A → Finset (A × A)) : Prop where
  same : ∀ a, ∀ i ∈ B a, i.1+i.2 = a
  card : ∀ a, ((B a).card:ℝ) ≤ exp (D:ℝ)
  miss : (μ.pair μ).prob (fun i => i ∉ B (i.1+i.2)) ≤ exp (-5*L)
  energy_le : (∑ a, energy (∑ i ∈ B a, (√(μ i.1 * μ i.2):ℂ) • test σ i)) ≤ exp (-100*(D:ℝ))

theorem lists_of_small (h : Scale d D n K L) (hc : Balance.Close p μ L)
    (hl : PairList p K D B) (hu : ∀ a, ‖σ a‖ = 1) (hb : residualSum p σ ≤ exp (-20*L))
    {V : A → ℝ} (hv : ∀ a, 0 ≤ V a)
    (he : (∑ a, ∑ b, (√(μ a * μ b) - p a * p b * V (a+b))^2) ≤ exp (-190*(D:ℝ))) :
    ∃ C, Lists μ σ D L C := by
  let δ := exp (-100*(D:ℝ))
  let C a := prune (p.pair p) (test σ) δ (B a)
  have hs (a) (i) (hi : i ∈ C a) : i.1+i.2 = a := hl.same _ _ (prune_sub _ _ _ _ hi)
  have ht (a) : ((C a).card:ℝ) ≤ exp (D:ℝ) := by
    exact (Nat.cast_le.mpr (card_le_card (prune_sub _ _ _ _))).trans ((hl.card a).trans
      (exp_le_exp.mpr (by linarith only [h.D1])))
  refine ⟨C,hs,ht,?_,?_⟩
  · have hm : (p.pair p).prob (fun i => i ∉ B (i.1+i.2)) ≤ exp (-20*L) :=
      hl.miss.trans ((le_add_of_nonneg_right (inv_nonneg.mpr (pow_nonneg h.Kpos.le 400))).trans (costs h).1)
    refine (pair_price hc _).trans (price h hm ?_)
    exact (prune_miss (p.pair p) _ (test σ) δ B hl.same).trans
      ((residual_bound hu hl.same p).trans (add_le_add hb le_rfl))
  · let q (i : A × A) := √(μ.pair μ i)
    have hq : (∑ i, q i ^ 2) = 1 := by
      simp only [q,sq_sqrt ((μ.pair μ).nn _), (μ.pair μ).total]
    refine (total_energy (test σ) (p.pair p) q C (fun i => i.1+i.2) V hv
      (exp_pos _).le (exp_le_one_iff.mpr (by linarith only [h.D1]))
      ht hs (fun _ i _ => test_size hu i) (fun _ => prune_good _ _ _ _) (exp_pos _).le).trans ?_
    rw [hq,Fintype.sum_prod_type]
    exact numerical (by linarith only [h.large]) he

end LogRank.Scalar
