module
public import LogRank.CubePower.Independent
public import LogRank.CubePower.Strings

/-! Combining the repeated-register telescope with the independent-label bound. -/
@[expose] public section
noncomputable section
namespace LogRank.CubePower
open Entropy PowersEntropy SongZhang SongZhang.Gram Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X ι κ τ σ : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype τ] [Fintype σ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq τ] [DecidableEq σ] {μ : Law X}


lemma half_mass {g : X → ℝ} {c : ℝ} (hc : 0 < c) (hn : ∀ x, 0 ≤ g x)
    (h : μ.E g ≤ c/2) : 1/2 ≤ μ.prob (fun x => g x ≤ c) := by
  let A := fun x => g x ≤ c
  have he : c * μ.prob (fun x => ¬A x) ≤ μ.E g := by
    rw [Law.prob_E,← Law.E_mul_left]
    refine μ.E_mono fun x _ => ?_
    split
    next hh => rw [mul_one]; exact (not_le.mp hh).le
    rw [mul_zero]; exact hn x
  have hh := congrArg (fun t => c*t) (event_add μ A)
  change 1/2 ≤ μ.prob A
  apply le_of_mul_le_mul_left _ hc
  linarith

def response (Q : Mat (ι × κ)) (f : X → ι → ℝ) (v : X → κ → ℝ) (x : X) :=
  fixRight Q (v x) *ᵥ f x

omit [Fintype X] in
lemma response_bounds {Q : Mat (ι × κ)} (hq : Contractive Q)
    {f : X → ι → ℝ} {v : X → κ → ℝ} {x : X} {τ : ℝ}
    (ht : 0 < τ) (hf : f x ⬝ᵥ f x ≤ 1) (hv : v x ⬝ᵥ v x = 1)
    (hs : τ ≤ quad Q (pairVec (f x) (v x))) :
    0 < response Q f v x ⬝ᵥ response Q f v x ∧
    response Q f v x ⬝ᵥ response Q f v x ≤ 1 := by
  rw [← fixRight_quad] at hs
  exact ⟨(sq_pos_of_pos ht).trans_le (response_lower ht.le hf hs),
    (effect_norm (hq.fixRight hv) _).trans hf⟩

theorem barrier {Q : Mat (ι × κ)} (hq : Contractive Q)
    (f : X → ι → ℝ) (v : X → κ → ℝ)
    {K D τ ε α : ℝ} {n J b : ℕ}
    (hk : 0 < K) (hd : 0 ≤ D) (ht : 0 < τ) (he : 0 < ε) (he' : ε ≤ 1)
    (hn : 0 < n) (hn' : 64 ≤ (n:ℝ)*τ^2)
    (hb : 0 < b) (hcard : Fintype.card κ ≤ Fintype.card ι ^ b)
    (hf : ∀ x, 0 < μ x → f x ⬝ᵥ f x ≤ 1)
    (hv : ∀ x, 0 < μ x → v x ⬝ᵥ v x = 1)
    (hs : ∀ x, 0 < μ x → τ ≤ quad Q (pairVec (f x) (v x)))
    (htr : ∀ x, 0 < μ x → (fixRight Q (v x)).trace ≤ α)
    (a : Signal μ ι) (ha : ∀ x, a.v x = direction (response Q f v x))
    (ha' : a.Balanced K)
    (hcap : ∀ W : Mat ι, Contractive W → D * W.trace ≤ 1 →
      μ.E (fun x => quad W (f x)) ≤ τ^2/8)
    (hc : 2 * (D * (n * α)) + 2 * ((1 + log 2 - ((2*(b*n))^J:ℕ) * log ε)/K) <
      ε * (τ^2/4)) :
    (J:ℝ) * ((3/4)*(-log ε) - 2 * log 2) ≤ 5 * log (Fintype.card ι:ℝ) := by
  obtain ⟨W,hw⟩ := cut_exists a.ensemble.state.psd hd
  let L := 1-W
  let g := response Q f v
  let A := fun x => quad W (f x) ≤ τ^2/4
  have ht' : 0 < τ^2/4 := by positivity
  have hA : 1/2 ≤ μ.prob A := by
    apply half_mass ht' (fun x => quad_nonneg hw.effect.1 (f x))
    linarith only [hcap W hw.effect (hw.cost.trans_eq a.ensemble.state.tr)]
  have hA' : 0 < μ.prob A := lt_of_lt_of_le (by norm_num) hA
  have hu (x) (hx : 0 < μ x) : 0 < g x ⬝ᵥ g x ∧ g x ⬝ᵥ g x ≤ 1 :=
    response_bounds hq ht (hf x hx) (hv x hx) (hs x hx)
  have hy (x) (hx : 0 < μ x) (hax : A x) : τ^2/4 ≤ (L *ᵥ g x) ⬝ᵥ (L *ᵥ g x) := by
    have h := hs x hx
    rw [← fixRight_quad] at h
    exact remove_low_mass ht (hf x hx) (hu x hx).2 h hw.symm hw.idem hax
  obtain ⟨G,hg⟩ := cut_exists (lifted_pos (L := L) hn hq)
    (show 0 ≤ (n:ℝ)⁻¹ by positivity)
  let u : Signal (μ.condition A) ι := ⟨fun x => direction (L *ᵥ g x),fun x hx => by
    obtain ⟨hx,hax⟩ := (μ.condition_pos_iff _ hA' _).mp hx
    exact direction_unit (ht'.trans_le (hy x hx hax))⟩
  let w : Signal (μ.condition A) (Fin n → κ) := ⟨fun x => copiesVec (Fin n) (v x),
    fun x hx => copies_unit _ (hv x (event_ac μ A x hx))⟩
  have hdim : Fintype.card (Fin n → κ) ≤ Fintype.card ι ^ (b*n) := by
    rw [Fintype.card_fun,Fintype.card_fin,pow_mul]
    exact Nat.pow_le_pow_left hcard _
  refine u.grouped w hg.symm hg.idem (Nat.mul_pos hb hn) hdim he he' ?_ ?_
  · rw [← (μ.condition A).E_const (3/4)]
    refine Law.E_mono _ ?_
    intro x hx
    obtain ⟨hx,hax⟩ := (μ.condition_pos_iff _ hA' _).mp hx
    exact amplified_success ht hn hn' hq hw.symm_low hw.idem_low hg
      (hv x hx) (hf x hx) (hy x hx hax)
  intro z hz
  have hz' := event_ac μ A z hz
  let F := fixRight G (w.v z)
  have hF : Contractive F := hg.effect.fixRight (w.unit z hz)
  have htrace : F.trace ≤ n*α :=
    (amplified_trace hn hq hw.symm_low hw.idem_low hg (hv z hz')).trans
      (mul_le_mul_of_nonneg_left (htr z hz') (Nat.cast_nonneg _))
  have htail := independent_tail (N := (2*(b*n))^J) a hk ht he ha' hw hF g ha hu A hA hy
    (lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left htrace hd) (by norm_num)) le_rfl) hc)
  simp only [F,fixRight_quad] at htail
  exact htail

end LogRank.CubePower
