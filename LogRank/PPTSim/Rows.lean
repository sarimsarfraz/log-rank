module
public import LogRank.PPTSim.Separation

/-! The entropy charge telescopes down a recursive partition of representative rows. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Sim
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X Y I J K L : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Fintype K] [Fintype L]


variable {S : Finset X} {f : X → Y → Bool}
    [DecidableEq I] [DecidableEq J] {ρ : X → State I} {σ : Y → State J}
    {T : Mat (I × J)} {γ : ℝ}

omit [Fintype Y] in
lemma rows_charge (hp : ProductBound) (h : Decides f ρ σ T γ) (hγ : 0 < γ)
    (hd : Distinct f S) (hs : S.Nonempty) :
    log S.card ≤ rate J γ * (mean (flat S hs) ρ).H := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases eq_or_lt_of_le (show 1 ≤ S.card from card_pos.mpr hs) with h₁|h₁
    · rw [← h₁,Nat.cast_one,log_one]
      exact mul_nonneg (rate_nn _ _) (State.H_nn _)
    obtain ⟨a⟩ := hd.cut h₁
    obtain ⟨c⟩ := hd.partition hs a.y
    have he := ordered hp h.1 hγ (c.separated h hγ) (c.law hs) (c.law_le hs h₁)
    rw [c.entropy,holevo,c.average,mul_sub] at he
    have hi : (c.law hs).E (fun i => log (c.cell i).card) ≤
        rate J γ * (c.law hs).E (fun i => (c.messages ρ i).H) := by
      rw [← Law.E_mul_left]
      exact (c.law hs).E_mono fun i _ =>
        ih _ (c.strict h₁ i) (hd.mono (c.inside i)) (c.each i)
    linarith only [he,hi]

lemma rows_bound (hp : ProductBound) (h : Decides f ρ σ T γ) (hγ : 0 < γ) :
    log (univ.image f).card ≤ rate J γ * bitsize I := by
  let R := univ.image f
  have hex (r : ↥R) : ∃ x, f x = r.val := by
    obtain ⟨x,_,h⟩ := mem_image.mp r.property
    exact ⟨x,h⟩
  choose g hg using hex
  have hd : Distinct (fun r : ↥R => r.val) univ :=
    fun _ _ _ _ he => Subtype.ext he
  have hc : Decides (fun r : ↥R => r.val) (fun r => ρ (g r)) σ T γ := by
    refine ⟨h.1,fun r y => ?_⟩
    simpa only [hg] using h.2 (g r) y
  by_cases hr : R.Nonempty
  · obtain ⟨x,hx⟩ := hr
    let r : ↥R := ⟨x,hx⟩
    have hb := rows_charge hp hc hγ hd ⟨r,mem_univ _⟩
    rw [card_univ,Fintype.card_coe] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (state_size _) (rate_nn _ _))
  · change log R.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp hr,card_empty,Nat.cast_zero,log_zero]
    exact mul_nonneg (rate_nn _ _) (bitsize_nonneg _)

theorem simulation (hp : ProductBound) : Simulation := by
  intro γ hγ _
  refine ⟨16*coefficient γ,mul_pos (by norm_num) (coefficient_positive hγ),?_⟩
  intro X Y I J _ _ _ _ _ _ f ρ σ T ht
  have hx := rows_bound hp ht hγ
  have hy := rows_bound hp ht.exchange hγ
  unfold rate charge bitsize at hx hy
  constructor
  · exact hx.trans_eq (by ring)
  · exact hy.trans_eq (by ring)

end LogRank.PPT.Sim
