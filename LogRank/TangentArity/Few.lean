module
public import LogRank.TangentArity.Fixed

/-! Simultaneous estimates over short sets of slots. -/

@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker


open Prune ScaleTransfer.Coord

variable {A I X : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
  [Fintype X] {μ : Law X} {u : Signal μ I} {T R : Finset A}
  {F : Matrix (A → I) I ℝ} {u₀ : I} {i₀ : Fin T.card}
  {m n p E m₀ L Lr : ℕ} {S k q C D Z : ℝ}
  {r : ℕ}

def few (A : Type) [Fintype A] [DecidableEq A] (p : ℕ) :=
  univ.filter fun T : Finset A => T.card ≤ p

lemma few_count (ha : (Fintype.card A:ℝ) ≤ S) (hs : 1000 ≤ S) :
    ((few A p).card:ℝ) ≤ 2*S^(2*p) := by
  have h : 0 < S := by linarith
  have ht : (Fintype.card A:ℝ)*(1/S^2) ≤ 1/2 := by
    rw [mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  rw [← div_le_iff₀ (by positivity),← mul_one_div,← nsmul_eq_mul,← sum_const]
  refine le_trans (b:=∑ T ∈ few A p, (1/S^2)^T.card) (sum_le_sum ?_) ?_
  · intro T hT
    rw [div_pow,one_pow,← pow_mul]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_left _ (mem_filter.mp hT).2))
  refine le_trans (sum_le_univ_sum_of_nonneg (fun _ => by positivity)) ?_
  rw [← powerset_univ,Transport.sum_powers,card_univ]
  exact Transport.degree_sum (by positivity) ht

omit [DecidableEq I] in
lemma Budget.usual (g : Budget I m n p E m₀ S k q C D Z L Lr)
    (ha : (Fintype.card A:ℝ) ≤ S)
    (hr : 100 ≤ r) {P : Finset A → X → Prop}
    (h : ∀ s : Finset A, s.card ≤ p → Usual μ q (r+1) (P s)) :
    Usual μ q r (fun x => ∀ s : Finset A, s.card ≤ p → P s x) := by
  have ht : ((few A p).card:ℝ) ≤ exp (q^100) := by
    refine (few_count ha g.base).trans (le_trans ?_ g.room.short)
    refine le_trans ?_ (g.power (by have := g.order; omega : 2*p+1 ≤ 2000*p))
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right (by linarith only [g.base]) (pow_nonneg g.pos.le _)
  refine (Usual.all (F:=P) g.room hr ht (fun s hs => h s (mem_filter.mp hs).2)).mono ?_
  exact fun _ _ hx s hs => hx s (mem_filter.mpr ⟨mem_univ _,hs⟩)



open Transport

def GridGood (u : Signal μ I) (F : Matrix (A → I) I ℝ)
    (p : ℕ) (S Z : ℝ) (y : I → ℂ) (x : X) : Prop :=
  ∀ T R : Finset A, Disjoint T R → T.card < p → R.card < p →
    SlotTests u F T R (accuracy S p) (principal S Z T.card R.card / 2 + extra T.card)
      (word y) x

omit [DecidableEq I] in
lemma word_unit {y : I → ℂ} (hy : cnorm y ≤ 1) :
    cnorm (word y : (A → I) → ℂ) ≤ 1 := cprod_one (v:=fun _ : A => y) (V:=fun _ => I)
      (fun _ => hy)

lemma empty_one (I : Type) [Fintype I] [DecidableEq I] (T : Finset A) :
    cnorm (fun _ : Words I (T∪Tᶜ)ᶜ => (1:ℂ)) ≤ 1 := by
  rw [cnorm_iff zero_le_one]
  simp

namespace Trial
variable (h : Trial u F m n p E m₀ S k q C D Z L Lr)
include h

theorem at_point {y : I → ℂ} (hy : cnorm y ≤ 1) :
    Usual μ q 19995 (GridGood u F p S Z y) := by
  let P := fun (T R : Finset A) (x : X) => Disjoint T R → T.card < p → R.card < p →
    SlotTests u F T R (accuracy S p) (principal S Z T.card R.card / 2 + extra T.card)
      (word y) x
  have he (T R : Finset A) : Usual μ q 19997 (P T R) := by
    by_cases hd : Disjoint T R ∧ T.card < p ∧ R.card < p
    · exact (h.fixed hd.1 hd.2.1 hd.2.2 (word_unit hy)).mono fun _ _ hx _ _ _ => hx
    exact Usual.everywhere fun _ _ h₁ h₂ h₃ => (hd ⟨h₁,h₂,h₃⟩).elim
  have h₁ (T : Finset A) := h.g.usual h.count (by decide : 100 ≤ 19996)
    (P:=P T) (fun R _ => he T R)
  have h₂ := h.g.usual h.count (by decide : 100 ≤ 19995)
    (P:=fun T x => ∀ R : Finset A, R.card ≤ p → P T R x)
    (fun T _ => h₁ T)
  exact h₂.mono fun x _ hx T R hd ht hr => hx T ht.le R hr.le hd ht hr

theorem remainder :
    Usual μ q 19996 (fun x => ∀ z, Diffuse u F (accuracy S p) z →
      Remainder (lift (F *ᵥ u.v x)) p S Z z) := by
  let P := fun (T : Finset A) x => T.card = p →
    SlotTests u F T Tᶜ (accuracy S p) (Z/S^(2*T.card)) (fun _ => 1) x
  have he (T : Finset A) : Usual μ q 19997 (P T) := by
    by_cases ht : T.card = p
    · have h₀ := h.grouped (disjoint_compl_right (a:=T)) (by rw [ht]; exact h.g.order)
        ht.le (Or.inr ht) (empty_one I T)
      have hs := h.g.pos
      have hz := zero_lt_one.trans_le h.g.z
      exact h₀.mono fun _ _ hx _ => hx.mono (half_le_self (by positivity))
    exact Usual.everywhere fun _ _ h' => (ht h').elim
  have hm := h.g.usual h.count (by decide : 100 ≤ 19996) (P:=P) (fun T _ => he T)
  exact hm.mono fun _ _ hx z hz T ht w hw => hx T ht.le ht z hz w hw

end Trial
end LogRank.TangentArity.Cut
