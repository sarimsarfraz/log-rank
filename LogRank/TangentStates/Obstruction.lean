module
public import LogRank.TangentStates.Independent
public import LogRank.TangentStates.Groups

/-! An information lower bound from success against a rare reference. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X ι κ : Type} [Fintype X] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] {μ : Law X}

theorem obstruction {Q : Mat (ι × κ)} (hq : Contractive Q)
    (f : X → ι → ℝ) (v : X → κ → ℝ)
    {K D τ ε α R : ℝ} {Ω : Mat ι} (hΩ : Ω.PosSemidef) {n J b : ℕ}
    (hk : 0 < K) (hd : 0 < D) (ht : 0 < τ) (he : 0 < ε) (he' : ε ≤ 1)
    (hn : 0 < n) (hn' : 64 ≤ (n:ℝ)*τ^2)
    (hb : 0 < b) (hι : log (Fintype.card ι:ℝ) ≤ R)
    (hcard : log (Fintype.card κ:ℝ) ≤ b*R)
    (hf : ∀ x, 0 < μ x → f x ⬝ᵥ f x ≤ 1)
    (hv : ∀ x, 0 < μ x → v x ⬝ᵥ v x = 1)
    (hs : ∀ x, 0 < μ x → τ ≤ quad Q (pairVec (f x) (v x)))
    (htr : ∀ x, 0 < μ x → (fixRight Q (v x) * Ω).trace ≤ α)
    (a : Signal μ ι) (ha : ∀ x, a.v x = direction (response Q f v x))
    (ha' : a.Balanced K)
    (hcap : ∀ W : Mat ι, Contractive W → (W * Ω).trace ≤ 2/D →
      μ.E (fun x => quad W (f x)) ≤ τ^2/8)
    (hc : 2 * (D * (n * α)) + 2 * ((1 + log 2 - ((2*(b*n))^J:ℕ) * log ε)/K) <
      ε * (τ^2/4)) :
    (J:ℝ) * ((3/4)*(-log ε) - 2 * log 2) ≤ 5 * R := by
  obtain ⟨L,hw⟩ := clip hΩ a.ensemble.state.psd a.ensemble.state.tr.le hd
  let W := 1-L
  have hw' : Contractive W := complement hw.effect
  have hl := symm_of_psd hw.effect.1
  let g := response Q f v
  let A := fun x => quad W (f x) ≤ τ^2/4
  have ht' : 0 < τ^2/4 := by positivity
  have hA : 1/2 ≤ μ.prob A := by
    apply half_mass ht' (fun x => quad_nonneg hw'.1 (f x))
    linarith only [hcap W hw' hw.loss]
  have hA' : 0 < μ.prob A := lt_of_lt_of_le (by norm_num) hA
  have hu (x) (hx : 0 < μ x) : 0 < g x ⬝ᵥ g x ∧ g x ⬝ᵥ g x ≤ 1 :=
    response_bounds hq ht (hf x hx) (hv x hx) (hs x hx)
  have hy (x) (hx : 0 < μ x) (hax : A x) : τ^2/4 ≤ (L *ᵥ g x) ⬝ᵥ (L *ᵥ g x) := by
    have h := hs x hx
    rw [← fixRight_quad] at h
    simpa only [W,sub_sub_cancel] using
      retain ht (hf x hx) (hu x hx).2 h (symm_of_psd hw'.1) hw' hax
  obtain ⟨G,hg⟩ := cut_exists (lifted_pos (L := L) hn hq)
    (show 0 ≤ (n:ℝ)⁻¹ by positivity)
  let u : Signal (μ.condition A) ι := ⟨fun x => direction (L *ᵥ g x),fun x hx => by
    obtain ⟨hx,hax⟩ := (μ.condition_pos_iff _ hA' _).mp hx
    exact direction_unit (ht'.trans_le (hy x hx hax))⟩
  let w : Signal (μ.condition A) (Fin n → κ) := ⟨fun x => copiesVec (Fin n) (v x),
    fun x hx => copies_unit _ (hv x (event_ac μ A x hx))⟩
  have hdim : log (Fintype.card (Fin n → κ):ℝ) ≤ ((b*n:ℕ):ℝ)*R := by
    rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,log_pow,Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left hcard (Nat.cast_nonneg (α := ℝ) n)).trans_eq (by ring)
  refine grouped u w hg.symm hg.idem (Nat.mul_pos hb hn) hι hdim he he' ?_ ?_
  · rw [← (μ.condition A).E_const (3/4)]
    refine Law.E_mono _ ?_
    intro x hx
    obtain ⟨hx,hax⟩ := (μ.condition_pos_iff _ hA' _).mp hx
    exact response_success ht hn hn' hq hl hw.effect hg
      (hv x hx) (hf x hx) (hy x hx hax)
  intro z hz
  have hz' := event_ac μ A z hz
  let F := fixRight G (w.v z)
  have hF : Contractive F := hg.effect.fixRight (w.unit z hz)
  have htrace : (F * Ω).trace ≤ n*α :=
    (reference_cost hn hq hΩ hl hw.same hg (hv z hz')).trans
      (mul_le_mul_of_nonneg_left (htr z hz') (Nat.cast_nonneg _))
  have htail := reference_tail (N := (2*(b*n))^J) a hk ht he ha' hw hF g ha hu A hA hy
    (lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left htrace hd.le) (by norm_num)) le_rfl) hc)
  simp only [F,fixRight_quad] at htail
  exact htail

end LogRank.TangentStates
