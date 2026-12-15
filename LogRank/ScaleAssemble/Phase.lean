module
public import LogRank.ScaleAssemble.Recovery

/-! Conditioning on one of four fixed directions works even for empty output families. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleAssemble
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleTransfer ScaleTransfer.Coord ScaleSlice ScaleCuts ScaleWeight ScaleProduct
open ScaleAlgebra (push push_apply push_mul_apply push_gram)

variable {X V U I J H : Type} [Fintype X] [Fintype V] [Fintype U] [Fintype I] [Fintype J]
  [Fintype H] {W : J → Type} [∀ j, Fintype (W j)]
  {S : I → Type} [∀ i, Fintype (S i)]
  {μ ν : Law X} {u : X → U → ℝ} {v : X → V → ℝ} {w : X → ∀ j, W j → ℝ}
  {s : X → H → ℝ} {A : Matrix ((∀ j, W j) × H) (V × U) ℝ}
  {N : Gauge U} {M : Gauge H}
  {K a b c B D P R Q T κ τ ξ ε : ℝ} {L : ℕ}

variable {Y : Type} {d r : ℝ}

def phases : Finset ℂ := {1,-1,Complex.I,-Complex.I}

lemma phases_size : (phases.card : ℝ) ≤ 4 := by
  unfold phases
  have h : (#{(1:ℂ),-1,Complex.I,-Complex.I} : ℕ) ≤ 4 := by
    apply (card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (card_insert_le _ _).trans
    simp
  exact_mod_cast h

lemma phases_norm {q : ℂ} (hq : q ∈ phases) : ‖q‖ = 1 := by
  simp only [phases,mem_insert,mem_singleton] at hq
  rcases hq with rfl|rfl|rfl|rfl <;> simp

lemma phases_cover {z : ℂ} (hz : 6*d < ‖z‖) :
    ∃ q ∈ phases, 3*d ≤ project q z := by
  by_contra! hn
  have h₁ := hn 1 (by simp [phases])
  have h₂ := hn (-1) (by simp [phases])
  have h₃ := hn Complex.I (by simp [phases])
  have h₄ := hn (-Complex.I) (by simp [phases])
  simp only [project,neg_mul,one_mul,Complex.neg_re,Complex.I_mul_re,neg_neg] at h₁ h₂ h₃ h₄
  have ha : |z.re| < 3*d := abs_lt.mpr ⟨by linarith only [h₂],h₁⟩
  have hb : |z.im| < 3*d := abs_lt.mpr ⟨by linarith only [h₃],h₄⟩
  linarith only [hz,ha,hb,Complex.norm_le_abs_re_add_abs_im z]

lemma condition_on {P : X → Prop} (hp : exp (-r) ≤ μ.prob P) :
    ∃ ν : Law X, Change μ ν r ∧ ∀ x, 0 < ν x → P x := by
  have h₀ := (exp_pos _).trans_le hp
  have h₁ : -log (μ.prob P) ≤ r := neg_le.mp ((le_log_iff_exp_le h₀).mpr hp)
  refine ⟨μ.condition P,(change_condition P h₀).mono h₁,fun x hx => ?_⟩
  by_contra hh
  rw [Law.condition_apply _ _ h₀,ite_eq_right hh,zero_div] at hx
  exact lt_irrefl _ hx

lemma choose_on [Nonempty Y] {P : X → Y → Prop}
    (h : ∀ x, 0 < μ x → ∃ y, P x y) :
    ∃ f : X → Y, ∀ x, 0 < μ x → P x (f x) := by
  have hh (x : X) : ∃ y : Y, 0 < μ x → P x y := by
    by_cases hx : 0 < μ x
    · obtain ⟨y,hy⟩ := h x hx
      exact ⟨y,fun _ => hy⟩
    exact ⟨Classical.arbitrary _,fun hp => (hx hp).elim⟩
  choose f hf using hh
  exact ⟨f,hf⟩

theorem select_phase [Nonempty Y] (P : X → Y → Prop) (z : X → Y → ℂ)
    (h : exp (-r) < μ.prob (fun x => ∃ y, P x y ∧ 6*d < ‖z x y‖)) :
    ∃ (ν : Law X) (q : ℂ) (f : X → Y), Change μ ν (r+4) ∧ ‖q‖ = 1 ∧
      ∀ x, 0 < ν x → P x (f x) ∧ 3*d ≤ project q (z x (f x)) := by
  let E (q : ℂ) (x : X) := ∃ y, P x y ∧ 3*d ≤ project q (z x y)
  have hh : ∃ q ∈ phases, exp (-(r+4)) ≤ μ.prob (E q) := by
    by_contra! hn
    have hc := ScaleBalance.union_bound μ phases E (fun q hq => (hn q hq).le)
    have hm : exp (-r) < (phases.card:ℝ) * exp (-(r+4)) := by
      refine h.trans_le (le_trans (μ.prob_mono ?_) hc)
      intro x hx
      obtain ⟨y,hy,ht⟩ := hx
      obtain ⟨q,hq,he⟩ := phases_cover ht
      exact ⟨q,hq,y,hy,he⟩
    have hd : (phases.card:ℝ) ≤ exp 4 := by linarith only [phases_size,add_one_le_exp 4]
    have hb := hm.trans_le (mul_le_mul_of_nonneg_right hd (exp_pos _).le)
    rw [← exp_add,show 4 + -(r+4) = -r by ring] at hb
    exact lt_irrefl _ hb
  obtain ⟨q,hq,hp⟩ := hh
  obtain ⟨ν,hν,hs⟩ := condition_on hp
  obtain ⟨f,hf⟩ := choose_on (P := fun x y => P x y ∧ 3*d ≤ project q (z x y)) hs
  exact ⟨ν,q,f,hν,phases_norm hq,hf⟩

end LogRank.ScaleAssemble
