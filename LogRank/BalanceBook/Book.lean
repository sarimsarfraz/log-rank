module
public import LogRank.BalanceBook.Pair

/-!
# Cancellation on short pair lists for the new step law

Use the original law to remove unlisted and reducible pairs.
Discard entire sums with excessive relative residual, then pass
to the new law and its common amplitude multiplier.
-/
@[expose] public section
noncomputable section
namespace LogRank.BalanceBook
open Entropy Entropy.Law MonoidTest Finset Real GroupEntropy CharacterMonoid CharacterMonoid.Key
open Stretched (small prob_mono_on prob_or)
open scoped Classical ComplexConjugate InnerProductSpace

variable {G A : Type} [Group G] [Fintype G] [Fintype A] {P : Table G A}
  {p μ : Law (Key P)} {u : Key P → G → ℂ} {d D n : ℕ} {K L : ℝ}
open SolvableSquare

theorem pruned (h : MarkedRows.Scale d D n K L) (hc : Balance.Close p μ L)
    {B : Key P → Finset (Key P × Key P)} (hl : MarkedRows.PairList p K D B)
    (hu : ∀ a, Coeff (charVal a) (u a)) (hn : ∀ a, 0 < p a → size (u a) = 1)
    (hr : (MonoidHeat.walk p 2).prob (fun w => w = bad) ≤ (K^400)⁻¹)
    (hb : (∑ a, size (bundle p u a)) ≤ exp (-20*L))
    {V : Key P → ℝ} (hv : ∀ a, 0 ≤ V a)
    (he : (∑ a, ∑ b, (√(μ a * μ b) - p a * p b * V (a+b))^2) ≤ exp (-190*(D:ℝ))) :
    ∃ C, MarkedPoly.Book μ u D L C := by
  let δ := exp (-100*(D:ℝ))
  let C a := prune (p.pair p) (prod u) δ (valid p B a)
  have hs (a) (i) (hi : i ∈ valid p B a) : i.1 + i.2 = a ∧ a ≠ bad :=
    ⟨hl.same a i (mem_filter.mp hi).1,(mem_filter.mp hi).2.1⟩
  have hf (a) (i) (hi : i ∈ C a) : i ∈ valid p B a := prune_sub _ _ _ _ hi
  have hc' (a) : ((C a).card:ℝ) ≤ exp (D:ℝ) := by
    refine (Nat.cast_le.mpr (card_le_card (show C a ⊆ B a from
      fun i hi => (mem_filter.mp (hf _ _ hi)).1))).trans ((hl.card a).trans ?_)
    exact exp_le_exp.mpr (by linarith only [h.D1])
  refine ⟨C,?_,hc',?_,?_⟩
  · intro a i hi
    obtain ⟨ha,hb,hc'⟩ := (mem_filter.mp (hf a i hi)).2
    exact ⟨(hs a i (hf _ _ hi)).1,ha,(hc.1 _).mpr hb,(hc.1 _).mpr hc'⟩
  · exact pruned_price h hc (prod u) (valid p B) bad (bundle p u) hs (unit_prod hu hn)
      (fun a ha => by rw [bundle,ite_eq_right ha]; rfl) (valid_miss h hl hr) hb
  · refine energy_book h C (fun a i hi => (hs a i (hf _ _ hi)).1) ?_ hc'
      (fun _ => prune_good _ _ _ _) hv he
    intro a i hi
    have hj := hf a i hi
    obtain ⟨ha,hb,hc'⟩ := (mem_filter.mp hj).2
    exact unit_prod hu hn i (by rw [(hs _ _ hj).1]; exact ha) (mul_pos hb hc')

theorem exists_book (h : MarkedRows.Scale d D n K L)
    (hh : log K ≤ 10^20*(D:ℝ)^2) (hp : small p K d) (ht : Balance.Stable p d K L)
    (hu : ∀ a, Coeff (charVal a) (u a)) (hn : ∀ a, 0 < p a → size (u a) = 1)
    (hr : (MonoidHeat.walk p 2).prob (fun w => w = bad) ≤ (K^400)⁻¹)
    (hb : (∑ a, size (bundle p u a)) ≤ exp (-20*L)) :
    ∃ μ : Law (Key P), ∃ B, Balance.Close p μ L ∧ MarkedPoly.Book μ u D L B := by
  have hself : Balance.Close p p L :=
    ⟨fun _ => Iff.rfl, fun x => le_mul_of_one_le_left (p.nn x) (one_le_exp_iff.mpr h.Lpos.le)⟩
  obtain ⟨hshort,hdec⟩ := ht p hself
  obtain ⟨B,hB⟩ := MarkedRows.pair_list h.hd h.hD h.hK h.hk hp hshort hdec
  obtain ⟨μ,V,hc,hv,he⟩ := Balance.factor h (hh.trans (mul_le_mul_of_nonneg_left h.D3 (by norm_num))) hp ht
  obtain ⟨C,hh⟩ := pruned h hc hB hu hn hr hb hv he
  exact ⟨μ,C,hc,hh⟩

end LogRank.BalanceBook
