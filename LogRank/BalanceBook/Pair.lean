module
public import LogRank.BalanceBook.Payment
public import LogRank.SolvableSquare.Cancel
public import LogRank.MarkedRows.PairList
public import LogRank.MarkedPoly.Book

/-! Identifying and discarding the pair classes with invalid tests. -/
@[expose] public section
noncomputable section
namespace LogRank.BalanceBook
open Entropy Entropy.Law MonoidTest Finset Real GroupEntropy CharacterMonoid CharacterMonoid.Key
open Stretched (small prob_mono_on prob_or)
open scoped Classical ComplexConjugate InnerProductSpace

variable {G A : Type} [Group G] [Fintype G] [Fintype A] {P : Table G A}
  {p μ : Law (Key P)} {u : Key P → G → ℂ} {d D n : ℕ} {K L : ℝ}

def valid (p : Law (Key P)) (B : Key P → Finset (Key P × Key P)) (a : Key P) :=
  (B a).filter fun i => a ≠ bad ∧ 0 < p i.1 ∧ 0 < p i.2

theorem bad_pair (p : Law (Key P)) :
    (p.pair p).prob (fun i => i.1+i.2 = bad) =
      (MonoidHeat.walk p 2).prob (fun w => w = bad) := by
  rw [show 2 = 1+1 by rfl,MonoidHeat.walk_succ,MonoidHeat.walk_one,MonoidHeat.conv,
    Stretched.prob_push]

theorem valid_miss (h : MarkedRows.Scale d D n K L)
    {B : Key P → Finset (Key P × Key P)} (hl : MarkedRows.PairList p K D B)
    (hr : (MonoidHeat.walk p 2).prob (fun w => w = bad) ≤ (K^400)⁻¹) :
    (p.pair p).prob (fun i => i ∉ valid p B (i.1+i.2)) ≤ exp (-20*L) := by
  have h₁ : (p.pair p).prob (fun i => i ∉ B (i.1+i.2)) ≤ 3*K^(-(1/100:ℝ)) := hl.miss
  have h₂ := (bad_pair p).le.trans hr
  refine (prob_mono_on _ ?_).trans ((prob_or _ _ _).trans
    ((add_le_add h₁ h₂).trans (costs h).1))
  intro i hi hn
  by_contra! hc
  exact hn (mem_filter.mpr ⟨hc.1,hc.2,pos_of_mul_pos_left hi (p.nn _),
    pos_of_mul_pos_right hi (p.nn _)⟩)

def prod (u : Key P → G → ℂ) (i : Key P × Key P) := u i.1 * u i.2

theorem unit_prod (hu : ∀ a, Coeff (charVal a) (u a))
    (hn : ∀ a, 0 < p a → size (u a) = 1)
    (i : Key P × Key P) (hi : i.1+i.2 ≠ bad) (hp : 0 < p.pair p i) :
    size (prod u i) = 1 := by
  have hs : Simple P (charVal i.1 * charVal i.2) := by
    rw [← charVal_add hi]
    exact charVal_simple _
  rw [prod,tensor_size (charVal_simple i.1) (charVal_simple i.2) hs (hu _) (hu _),
    hn _ (pos_of_mul_pos_left hp (p.nn _)),hn _ (pos_of_mul_pos_right hp (p.nn _)),one_mul]

theorem energy_book (h : MarkedRows.Scale d D n K L)
    (B : Key P → Finset (Key P × Key P))
    (hs : ∀ a, ∀ i ∈ B a, i.1+i.2 = a)
    (hu : ∀ a, ∀ i ∈ B a, size (prod u i) = 1)
    (ht : ∀ a, ((B a).card:ℝ) ≤ exp (D:ℝ))
    (hg : ∀ a, size (mix (prod u) (p.pair p) (B a)) ≤
      exp (-100*(D:ℝ)) * ∑ i ∈ B a, p.pair p i)
    {V : Key P → ℝ} (hv : ∀ a, 0 ≤ V a)
    (he : (∑ a, ∑ b, (√(μ a * μ b) - p a * p b * V (a+b))^2) ≤ exp (-190*(D:ℝ))) :
    (∑ a, energy (∑ i ∈ B a, (√(μ i.1 * μ i.2):ℂ) • (u i.1 * u i.2))) ≤ exp (-100*(D:ℝ)) := by
  let q (i : Key P × Key P) := √(μ.pair μ i)
  have hq : (∑ i, q i ^ 2) = 1 := by
    simp only [q,sq_sqrt ((μ.pair μ).nn _), (μ.pair μ).total]
  refine (total_energy (prod u) (p.pair p) q B (fun i => i.1+i.2) V hv
    (exp_pos _).le (exp_le_one_iff.mpr (by linarith only [h.D1]))
    ht hs hu hg (exp_pos _).le).trans ?_
  rw [hq,Fintype.sum_prod_type]
  exact numerical (by linarith only [h.large]) he

end LogRank.BalanceBook
