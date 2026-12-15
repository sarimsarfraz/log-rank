module
public import LogRank.AltChart.Cutoff

/-! Pull a small-index action back to its subgroup of unmarked permutations. -/
@[expose] public section
noncomputable section
namespace LogRank.AltChart
open AltProjective Chief Coordinate Finset Subgroup Equiv
open scoped Classical Pointwise commutatorElement

variable {I α T G H : Type} [Fintype α] [DecidableEq α] [Group T] [Group G] [Group H]

open Real

variable [Fintype I] {p : T →* Alt I α} {k : T →* H} {r : ℕ} {B : ℝ}

lemma half_marks {S : Marks I α} (hB : 0 ≤ B)
    (hc : cutoff r B ≤ (Fintype.card α:ℝ)) (hs : mass S ≤ 2 * log r) (i : I) :
    Fintype.card α ≤ 2 * (S i)ᶜ.card := by
  have hα : (2:ℝ) ≤ Fintype.card α := le_trans (by norm_num) ((cutoff_large hB).trans hc)
  have hl := GroupEntropy.half_le_log_two.trans (log_le_log (by norm_num) hα)
  have hsum : ((S i).card:ℝ) ≤ ∑ j, ((S j).card:ℝ) :=
    single_le_sum (f := fun j => ((S j).card:ℝ)) (fun j _ => Nat.cast_nonneg _) (mem_univ i)
  have ht := (mul_le_mul hl hsum (Nat.cast_nonneg _) (by linarith)).trans_eq
    (mul_comm _ _)
  unfold mass at hs
  unfold cutoff at hc
  have h : 2 * ((S i).card:ℝ) ≤ Fintype.card α := by
    nlinarith only [hc,hs,ht,hB,log_natCast_nonneg r,sq_nonneg (B+log r)]
  have h' : 2 * (S i).card ≤ Fintype.card α := by exact_mod_cast h
  rw [Finset.card_compl]
  omega

variable [Finite H]

lemma select (hp : Function.Surjective p) (L : Subgroup H)
    (hker : ∀ t, p t = 1 → k t ∈ L) (hr : L.index ≤ r)
    (hB : 0 ≤ B) (hc : cutoff r B ≤ (Fintype.card α:ℝ)) :
    ∃ S : Marks I α, mass S ≤ 2 * log L.index ∧ (∀ i, 5 ≤ (S i)ᶜ.card) ∧
      (∀ i, Fintype.card α ≤ 2 * (S i)ᶜ.card) ∧ (away p S).map k ≤ L := by
  let D := L.comap k
  have hK : p.ker ≤ D := fun t ht => hker t ht
  have hy : (D.map p).index ≤ L.index := by
    rw [D.index_map_eq hp hK]
    exact AltIndex.index_preimage L k
  obtain ⟨S,hs,h5,hf,_⟩ := AltIndex.marked (D.map p)
    ((cutoff_bound hB index_pos (hy.trans hr)).trans hc)
  have hm : mass S ≤ 2 * log L.index :=
    hs.trans (mul_le_mul_of_nonneg_left
      (log_le_log (Nat.cast_pos.mpr index_pos) (Nat.cast_le.mpr hy)) (by norm_num))
  refine ⟨S,hm,h5,half_marks hB hc (hm.trans (mul_le_mul_of_nonneg_left
    (log_le_log (Nat.cast_pos.mpr index_pos) (Nat.cast_le.mpr hr)) (by norm_num))),?_⟩
  exact map_le_iff_le_comap.mpr ((residual_le _).trans
    ((comap_mono hf).trans (comap_map_eq_self hK).le))

end LogRank.AltChart
