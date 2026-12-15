module
public import LogRank.AltIndex.Orbit

/-! A small index in a product of alternating groups forces few marked points. -/
@[expose] public section
noncomputable section
namespace LogRank.AltIndex
open AltProjective Sections Equiv Finset Subgroup Real
open scoped Classical Pointwise commutatorElement

variable {α : Type} [Fintype α] [DecidableEq α]

variable {I : Type} [Fintype I] (H : Subgroup (I → alternatingGroup α))

def piece (i : I) := H.comap (MonoidHom.mulSingle (fun _ : I => alternatingGroup α) i)

omit [Fintype I] in
lemma stable (g : I → alternatingGroup α) (hg : g ∈ H) (i : I) (k : alternatingGroup α)
    (hk : k ∈ piece H i) : g i * k * (g i)⁻¹ ∈ piece H i := by
  change Pi.mulSingle i k ∈ H at hk
  change Pi.mulSingle i (g i * k * (g i)⁻¹) ∈ H
  have h : Pi.mulSingle i (g i * k * (g i)⁻¹) = g * Pi.mulSingle i k * g⁻¹ := by
    ext j : 1
    by_cases he : j = i <;> simp [he]
  rw [h]
  exact H.mul_mem (H.mul_mem hg hk) (H.inv_mem hg)

lemma mark_one (hn : 10^4 * (1 + log (H.index:ℝ))^2 ≤ (Fintype.card α:ℝ)) (i : I) :
    ∃ W : Finset α, 4*Wᶜ.card^2 ≤ Fintype.card α ∧ 5 ≤ W.card ∧ AA W ≤ piece H i ∧
      ∀ g ∈ H, g i • W = W := by
  have he : log ((piece H i).index:ℝ) ≤ log H.index :=
    log_le_log (Nat.cast_pos.mpr index_pos) (Nat.cast_le.mpr (index_preimage H _))
  have hn' : 100 * (1 + log ((piece H i).index:ℝ)) ≤ (Fintype.card α:ℝ) := by
    nlinarith only [hn,he,log_natCast_nonneg H.index,sq_nonneg (log (H.index:ℝ))]
  obtain ⟨W,hw,hW,ha,hf⟩ := large (piece H i) hn'
  refine ⟨W,?_,hW,ha,fun g hg => hf (g i) (stable H g hg i)⟩
  have h : (Wᶜ.card:ℝ) ≤ 20 * log H.index := hw.trans (mul_le_mul_of_nonneg_left he (by norm_num))
  have h' : 4*(Wᶜ.card:ℝ)^2 ≤ Fintype.card α := by
    nlinarith only [hn,log_natCast_nonneg H.index,sq_nonneg (log (H.index:ℝ)),
      pow_le_pow_left₀ (Nat.cast_nonneg _) h 2]
  exact_mod_cast h'

/-- No transitivity or subdirectness assumptions on H. The bound charges
the sum of all mark counts to a single log index. -/
theorem marked (hn : 10^4 * (1 + log (H.index:ℝ))^2 ≤ (Fintype.card α:ℝ)) :
    ∃ S : I → Finset α, (∑ i, ((S i).card:ℝ)) * log (Fintype.card α) ≤ 2 * log H.index ∧
      (∀ i, 5 ≤ (S i)ᶜ.card) ∧
      Subgroup.pi Set.univ (fun i => AA (S i)ᶜ) ≤ H ∧
      ∀ g ∈ H, ∀ i, g i • (S i)ᶜ = (S i)ᶜ := by
  choose W hw h5 ha hf using mark_one H hn
  refine ⟨fun i => (W i)ᶜ,?_,by simpa only [compl_compl] using h5,?_,?_⟩
  · have he := orbit_price (H := H) W (fun i => (show 2 ≤ 5 by decide).trans (h5 i))
      (fun g hg i => hf i g hg)
    have hm : 0 < Fintype.card α := by
      have h : (0:ℝ) < Fintype.card α := by
        nlinarith only [hn,log_natCast_nonneg H.index,sq_nonneg (log (H.index:ℝ))]
      exact_mod_cast h
    have hp i : 0 < (Fintype.card α).choose (W i)ᶜ.card := Nat.choose_pos (card_le_univ _)
    have hc := log_le_log
      (Nat.cast_pos.mpr (prod_pos fun i _ => hp i)) (Nat.cast_le.mpr he)
    rw [Nat.cast_prod,Real.log_prod (fun i _ => (Nat.cast_pos.mpr (hp i)).ne')] at hc
    rw [sum_mul]
    refine (sum_le_sum (fun i _ => choose_price hm (hw i))).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hc (by norm_num)
  · simp only [compl_compl]
    exact Subgroup.pi_le_iff.mpr fun i => map_le_iff_le_comap.mpr (ha i)
  · simpa only [compl_compl] using (fun g hg i => hf i g hg)

end LogRank.AltIndex
