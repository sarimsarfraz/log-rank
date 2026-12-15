module
public import LogRank.CubePower.Telescope

/-! Binary measurement on paired strings. We retain the exact two log-two loss. -/
@[expose] public section
noncomputable section
namespace LogRank.CubePower
open Entropy PowersEntropy SongZhang SongZhang.Gram Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X ι κ τ σ : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype τ] [Fintype σ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq τ] [DecidableEq σ] {μ : Law X}


def refMass (ε : ℝ) (b : Bool) : ℝ := if b then 0 else 1-ε

lemma binary_lower (p : Law Bool) {ε : ℝ} (he : 0 < ε) (h1 : ε ≤ 1)
    (hp : 3/4 ≤ p true) :
    (3/4)*(-log ε) - log 2 ≤ testKL p (refMass ε) ε := by
  have ht : 0 < p true := lt_of_lt_of_le (by norm_num) hp
  have hh := p.H_le_log_card univ (fun x _ => mem_univ _)
  simp only [Law.H,Law.E,Fintype.sum_bool,card_univ,Fintype.card_bool,Nat.cast_ofNat] at hh
  simp only [testKL,refMass,Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,zero_add,
    sub_add_cancel,div_one,log_div ht.ne' he.ne']
  linarith [mul_le_mul_of_nonneg_right hp (neg_nonneg.mpr (log_nonpos he.le h1))]

lemma samples_bool (μ : Law X) (g : X → X → ℝ) :
    (μ.samples Bool).E (fun ω => g (ω true) (ω false)) = μ.E (fun z => μ.E fun x => g x z) := by
  simp only [Law.E,Law.samples_apply,Fintype.prod_bool,mul_sum]
  rw [← Fintype.sum_prod_type (fun z : X × X => μ z.1 * (μ z.2 * g z.2 z.1))]
  exact Fintype.sum_equiv (Equiv.boolArrowEquivProd X) _ _ fun ω =>
    show _ = μ (ω false) * (μ (ω true) * g (ω true) (ω false)) by ring

namespace Signal
variable (a : Signal μ ι) (b : Signal μ κ)

omit [DecidableEq ι] [DecidableEq κ] in
lemma copies_pair (n : ℕ) :
    ((a.prod b).ensemble.copies (Fin n)).state =
      ((a.copies n).prod (b.copies n)).ensemble.state.pull
        (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => ι) (fun _ => κ)) := by
  refine Ensemble.state_pull _ _ _ rfl ?_
  intro x i
  change (∏ j : Fin n, a.v x (i j).1 * b.v x (i j).2) = _
  rw [prod_mul_distrib]; rfl

omit [DecidableEq ι] [DecidableEq κ] in
lemma copies_independent (n : ℕ) :
    ((a.independent b).ensemble.copies (Fin n)).state =
      ((a.copies n).independent (b.copies n)).ensemble.state.pull
        (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => ι) (fun _ => κ)) := by
  refine Ensemble.state_pull _ _ _ rfl ?_
  intro x i
  change (∏ j : Fin n, a.v (x true) (i j).1 * b.v (x false) (i j).2) = _
  rw [prod_mul_distrib]; rfl

lemma deviation_prob (M : Measurement Bool (ι × κ)) {ε t : ℝ}
    (h : ∀ z, 0 < μ z →
      μ.prob (fun x => ε < quad (M.F true) (pairVec (a.v x) (b.v z))) ≤ t) :
    (μ.samples Bool).prob (M.deviation (a.independent b).ensemble (refMass ε) ε) ≤ t := by
  let B := (a.independent b).ensemble
  let T := fun x z => ε < quad (M.F true) (pairVec (a.v x) (b.v z))
  refine le_trans (b := (μ.samples Bool).prob (fun ω => T (ω true) (ω false))) ?_ ?_
  · rw [Law.prob_E,Law.prob_E]
    refine Law.E_mono _ ?_
    intro ω hω
    split
    next hω' =>
      rcases hω' with ⟨j,hj⟩
      cases j with
      | false =>
        have hl : B.test (M.F false) ω ≤ 1 :=
          ((M.contractive _).le _).trans_eq (B.unit _ hω)
        have hu : 1 < B.test (M.F false) ω := by simpa [refMass,B] using hj
        exact (hu.not_ge hl).elim
      | true =>
        have hu : T (ω true) (ω false) := by
          change refMass ε true + ε < quad (M.F true)
            (pairVec (a.v (ω true)) (b.v (ω false))) at hj
          simpa [T,refMass] using hj
        rw [ite_eq_left hu]
    next => split <;> norm_num
  rw [Law.prob_E,samples_bool μ (fun x z => if T x z then 1 else 0),← μ.E_const t]
  exact μ.E_mono fun z hz => by rw [← Law.prob_E]; exact h z hz

lemma measure (M : Measurement Bool (ι × κ)) {ε : ℝ} {n : ℕ}
    (he : 0 < ε) (he' : ε ≤ 1) (hn : 0 < n)
    (hc : 3/4 ≤ μ.E (fun x => quad (M.F true) (pairVec (a.v x) (b.v x))))
    (h : ∀ z, 0 < μ z →
      μ.prob (fun x => ε < quad (M.F true) (pairVec (a.v x) (b.v z))) ≤ ε^n) :
    (n : ℝ) * ((3/4)*(-log ε) - 2 * log 2) ≤ a.gain b n := by
  have ha : ((a.prod b).ensemble.copies (Fin n)).state.AC
      ((a.independent b).ensemble.copies (Fin n)).state := by
    rw [copies_pair,copies_independent]
    exact State.pull_ac _ _ _ ((a.copies n).ac (b.copies n))
  have hq (j : Bool) : 0 ≤ refMass ε j := by
    cases j <;> simp [refMass,he']
  have hb := M.compare (a.prod b).ensemble (a.independent b).ensemble
    he hq (by rw [Fintype.card_fin]; exact a.deviation_prob b M h) ha
  rw [Fintype.card_fin,copies_pair,copies_independent,State.pull_rel,rel_eq] at hb
  have ht := binary_lower (M.law (a.prod b).ensemble.state) he he'
    (by change (3:ℝ)/4 ≤ M.mass _ true; rw [M.test_eq]; exact hc)
  have hl := (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) n)).trans hb
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [gain]
  linarith only [hl,mul_le_mul_of_nonneg_right hp (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

theorem grouped {G : Mat (ι × κ)} {ε : ℝ} {d J : ℕ}
    (hs : Gᵀ = G) (hi : G * G = G)
    (hd : 0 < d) (hcard : Fintype.card κ ≤ Fintype.card ι ^ d)
    (he : 0 < ε) (he' : ε ≤ 1)
    (hc : 3/4 ≤ μ.E (fun x => quad G (pairVec (a.v x) (b.v x))))
    (h : ∀ z, 0 < μ z →
      μ.prob (fun x => ε < quad G (pairVec (a.v x) (b.v z))) ≤ ε^((2*d)^J)) :
    (J:ℝ) * ((3/4)*(-log ε) - 2 * log 2) ≤ 5 * log (Fintype.card ι:ℝ) := by
  apply a.telescope b hd hcard
  intro j hj
  rw [← Nat.cast_pow]
  refine a.measure b (n := (2*d)^j) (yesNo G hs hi) he he' (by positivity) hc ?_
  intro z hz
  exact (h z hz).trans (pow_le_pow_of_le_one he.le he'
    (Nat.pow_le_pow_right (by positivity) hj.le))

end Signal
end LogRank.CubePower
