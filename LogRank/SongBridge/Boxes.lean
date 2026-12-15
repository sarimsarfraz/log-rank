module
public import LogRank.SongBridge.Scale

/-! Large rectangles under the original row and column laws. -/
@[expose] public section
noncomputable section
namespace LogRank.SongZhang.Bridge
open Entropy PowersEntropy Fractional Finset Matrix Real
open scoped Classical Matrix

variable {X Y : Type} [Fintype X] [Fintype Y]

def Large (M : Matrix X Y ℝ) (p : Law X) (q : Law Y) (A : ℝ) : Prop :=
  ∃ (P : X → Prop) (Q : Y → Prop) (s : ℝ),
    (∀ x y, P x → Q y → M x y = s) ∧ exp (-A) ≤ p.prob P ∧ exp (-A) ≤ q.prob Q

def Boxes (C : ℝ) (N : ℕ) : Prop :=
  ∀ R : ℕ, N ≤ R → ∀ {X Y : Type} [Fintype X] [Fintype Y]
    (M : Matrix X Y ℝ) (p : Law X) (q : Law Y),
    M.rank ≤ 2*R → (∀ x y, M x y = -1 ∨ M x y = 1) → Large M p q (C * scale R)

private lemma sign_pos (p : Law X) (q : Law Y) (M : Matrix X Y ℝ)
    (h : ∀ x y, M x y = -1 ∨ M x y = 1) : 0 < M.rank := by
  obtain ⟨x,_⟩ := p.exists_pos
  obtain ⟨y,_⟩ := q.exists_pos
  obtain ⟨S,_,hc,hs⟩ := basis_exists M univ univ
  rw [rankOn_univ] at hc
  by_contra! he
  have hS : S = ∅ := card_eq_zero.mp (by omega)
  obtain ⟨c,ht⟩ := hs x (mem_univ _)
  have hx := ht y (mem_univ _)
  rw [hS,sum_empty] at hx
  rcases h x y with ht|ht <;> linarith

private lemma trim {μ p : Law X} {B A c : ℝ} {P : X → Prop}
    (h : exp (-B) ≤ μ.prob P) (hp : ∀ x, μ x ≤ exp c * p x) (ha : B + c ≤ A) :
    exp (-A) ≤ p.prob (fun x => P x ∧ 0 < μ x) := by
  have h₁ : μ.prob P ≤ exp c * p.prob (fun x => P x ∧ 0 < μ x) := by
    rw [Law.prob,Law.prob,mul_sum]
    refine sum_le_sum fun x _ => ?_
    by_cases hP : P x
    · rcases (μ.nn x).eq_or_lt with hz|hx
      · rw [ite_eq_left hP,← hz]
        simp
      rw [ite_eq_left hP,ite_eq_left ⟨hP,hx⟩]
      exact hp x
    simp [hP]
  calc
    _ ≤ exp (-B - c) := exp_le_exp.mpr (by linarith)
    _ ≤ _ := by
      rw [exp_sub,div_le_iff₀ (exp_pos _),mul_comm]
      exact h.trans h₁

theorem boxes (hr : Regularization) (hc : Gram.Rectangles) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ 3 ≤ N ∧ Boxes C N := by
  obtain ⟨c,hc₀,m₀,hreg⟩ := hr
  obtain ⟨b,hb₀,n₀,hrect⟩ := hc
  refine ⟨256*(b+64000*c),m₀+n₀+10^6,by linarith,by omega,?_⟩
  intro R hR X Y _ _ M p q hrk hm
  let n := 2*R
  have hn : 10^6 ≤ n := by unfold n; omega
  have hn' : 1 ≤ n := by omega
  obtain ⟨hV,hV'⟩ := temp_bound hn
  have prep {I J : Type} [Fintype I] [Fintype J] (T : Matrix I J ℝ) (p : Law I) (q : Law J)
      (hT : T.rank ≤ n) (ha : ∀ i j, T i j = -1 ∨ T i j = 1) :
      ∃ μ : Law I, (∀ x, μ x ≤ exp (charge c n) * p x) ∧ regular T μ (4 * temp n) := by
    obtain ⟨α,hα,a,hcard,he,hw⟩ := chart T
    have hpos : 0 < Fintype.card α := hcard.symm ▸ sign_pos p q T ha
    have hs (x : I) (i : α) : a x i = -1 ∨ a x i = 1 := by
      obtain ⟨j,hj⟩ := he x i
      rw [hj]
      exact ha x j
    obtain ⟨μ,hb,hq⟩ := hreg p a (n := n) (by unfold n; omega) (by omega)
      hpos hs hV hV'
    refine ⟨μ,hb,?_⟩
    intro ι _ _ u K hu hu'
    refine hq u ?_ hu'
    intro i
    obtain ⟨w,h⟩ := hw ι K i
    exact ⟨w,fun x hx => (hu x hx i).trans (h x)⟩
  obtain ⟨μ,hμ,hμ'⟩ := prep M p q hrk hm
  obtain ⟨ν,hν,hν'⟩ := prep Mᵀ q p (by rw [rank_transpose]; exact hrk) (fun i j => hm j i)
  have hs (x y) : (M x y)^2 = 1 := by rcases hm x y with h|h <;> rw [h] <;> norm_num
  obtain ⟨ι,hι,hd,u,v,σ,hd₀,hd₁,hσ,hσ',hu,hv,hu',hv',he⟩ := coordinates hs hμ' hν'
  obtain ⟨P,Q,s,hmono,hl⟩ := hrect n (by unfold n; omega) μ ν u v σ hd₀ (hd₁.trans hrk)
    hσ hσ' hu hv hu' hv' (fun x y => by rw [he]; exact hs _ _)
  change exp (-(b * cube n * (ell n)^7)) ≤ _ at hl
  rw [mul_assoc] at hl
  have hcost : b * scale n + charge c n ≤ 256 * (b+64000*c) * scale R := by
    have hnR : 1 ≤ R := by omega
    have he : scale n ≤ 256 * scale R := scale_twice hnR
    linarith only [charge_bound hn' (by linarith : 0 ≤ c),
      mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ b+64000*c)]
  refine ⟨fun x => P x ∧ 0 < μ x,fun y => Q y ∧ 0 < ν y,s,?_,?_,?_⟩
  · intro x y hx hy
    have hh := hmono x y hx.1 hy.1
    rwa [he,anchor_eq μ x hx.2,anchor_eq ν y hy.2] at hh
  · exact trim (hl.trans (mul_le_of_le_one_right (μ.prob_nn _) (ν.prob_le_one _))) hμ hcost
  · exact trim (hl.trans (mul_le_of_le_one_left (ν.prob_nn _) (μ.prob_le_one _))) hν hcost

end LogRank.SongZhang.Bridge
