module
public import LogRank.ShortMoves.Round

/-! Temperature selection and truncation give a high-score rectangle. -/
@[expose] public section
noncomputable section
namespace LogRank.ShortMoves
open Finset
open scoped Classical Pointwise


open Real Entropy

variable {Z Ω : Type} [Fintype Ω] {t G a : ℝ} {m R : ℕ}

lemma score_good (M w : Z → ℝ) (U : Finset Z)
    (he : (∑ z ∈ U with M z ≠ a, exp (t*M z)) ≤
      (m:ℝ)*exp (-gap R m) * ∑ z ∈ U, exp (t*M z))
    (hw : ∀ z, exp (t*M z - 2) ≤ w z ∧ w z ≤ exp (t*M z)) :
    exp (-3) * (∑ z ∈ U, exp (t*M z)) ≤ ∑ z ∈ U, score M a R z * w z := by
  have hp : 0 ≤ penalty R := by unfold penalty; positivity
  have hs : 0 ≤ ∑ z ∈ U, exp (t*M z) := sum_nonneg (fun _ _ => (exp_pos _).le)
  have h₁ : exp (-2) * (∑ z ∈ U, exp (t*M z)) ≤ ∑ z ∈ U, w z := by
    rw [mul_sum]
    exact sum_le_sum fun z _ => by rw [← exp_add,add_comm,← sub_eq_add_neg]; exact (hw z).1
  have h₂ : penalty R * (∑ z ∈ U with M z ≠ a, w z) ≤
      exp (-3) * (∑ z ∈ U, exp (t*M z)) := by
    refine (mul_le_mul_of_nonneg_left ((sum_le_sum fun z _ => (hw z).2).trans he) hp).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (gap_error R m) hs
  have h₃ := mul_le_mul_of_nonneg_right
    (Factors.twice_exp (show (-3:ℝ)+1 ≤ -2 by norm_num)) hs
  rw [sum_score]
  linarith only [h₁,h₂,h₃]

lemma unweight (μ : Law Ω) (M : Z → ℝ) (U : Finset Z)
    (w : Z → Ω → ℝ) (ht : 0 ≤ t)
    (he : (∑ z ∈ U with M z ≠ a, exp (t*M z)) ≤
      (m:ℝ)*exp (-gap R m) * ∑ z ∈ U, exp (t*M z))
    (hw : ∀ z, exp (t*M z - 2) ≤ μ.E (w z) ∧ μ.E (w z) ≤ exp (t*M z))
    (hl : ∀ z, -G ≤ M z) :
    ∃ ω, exp (-(3+t*G)) * U.card ≤ ∑ z ∈ U, score M a R z * w z ω := by
  obtain ⟨ω,hω⟩ := exists_ge μ (fun ω => ∑ z ∈ U, score M a R z * w z ω)
  rw [Law.E_sum_finset] at hω
  simp only [Law.E_mul_left] at hω
  refine ⟨ω,le_trans ?_ ((score_good M (fun z => μ.E (w z)) U he hw).trans hω)⟩
  rw [neg_add,exp_add,mul_assoc,mul_comm (exp (-(t*G))),← nsmul_eq_mul,← sum_const]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => ?_) (exp_pos _).le
  rw [← mul_neg]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hl z) ht)

def cost (R m : ℕ) (G : ℝ) := 11 + 18*m*gap R m*G

lemma cost_pos (R m : ℕ) (hg : 0 ≤ G) : 0 ≤ cost R m G := by
  have := gap_pos R m
  unfold cost; positivity

lemma rescale (h : t ≤ 2*m*gap R m) (hg : 0 ≤ G) {a b : ℝ} (ha : 0 ≤ a)
    (he : exp (-(3+t*G))*a ≤ (Factors.limit t G)^2*b) :
    exp (-cost R m G)*a ≤ b := by
  apply le_of_mul_le_mul_left _ (pow_pos (show 0 < Factors.limit t G from exp_pos _) 2)
  refine le_trans ?_ he
  rw [← mul_assoc,sq,Factors.limit,← exp_add,← exp_add]
  refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) ha
  unfold cost
  linarith only [mul_le_mul_of_nonneg_right h hg]

variable {X Y ι : Type} [Fintype ι] {S : Finset ℝ}

theorem rectangle (M : X → Y → ℝ) (u : X → ι → ℝ) (v : Y → ι → ℝ)
    (hh : ∀ x y, M x y ∈ S)
    (hs : ∀ a ∈ S, ∀ b ∈ S, a < b → a+1 ≤ b)
    (hg : 0 ≤ G) (hu : ∀ x, u x ⬝ᵥ u x ≤ G) (hv : ∀ y, v y ⬝ᵥ v y ≤ G)
    (hm : ∀ x y, M x y = u x ⬝ᵥ v y) (R : ℕ)
    {A : Finset X} {B : Finset Y} (ha : A.Nonempty) (hb : B.Nonempty) :
    ∃ a ∈ S, ∃ P ⊆ A, ∃ Q ⊆ B,
      exp (-cost R S.card G) * (A ×ˢ B).card ≤
        ∑ z ∈ P ×ˢ Q, score (Function.uncurry M) a R z := by
  let D := Function.uncurry M
  obtain ⟨a,ha',t,ht,ht',he⟩ := concentrate D (A ×ˢ B) (ha.product hb)
    (fun z _ => hh z.1 z.2) hs (gap_pos R _)
  obtain ⟨Ω,_,μ,W,hw,hk⟩ := Factors.kernel (ι := ι) ht hg
  let w (z : X × Y) (ω : Ω) := W (u z.1) ω * W (v z.2) ω
  have h₁ (z : X × Y) :
      exp (t*D z - 2) ≤ μ.E (w z) ∧ μ.E (w z) ≤ exp (t*D z) := by
    rw [show D z = _ from hm z.1 z.2]
    exact hk _ _ (hu _) (hv _)
  have h₂ (z : X × Y) : -G ≤ D z := by
    rw [show D z = _ from hm z.1 z.2]
    exact (abs_le.mp (Factors.dot_bound hg (hu _) (hv _))).1
  obtain ⟨ω,hω⟩ := unweight μ D _ w ht he h₁ h₂
  obtain ⟨P,hP,Q,hQ,htot⟩ := round A B (score D a R)
    (fun x => W (u x) ω) (fun y => W (v y) ω) (show 0 ≤ Factors.limit t G from (exp_pos _).le)
    (fun x => hw _ (hu x) _) (fun y => hw _ (hv y) _)
  exact ⟨a,ha',P,hP,Q,hQ,rescale ht' hg (by positivity) (hω.trans htot)⟩

end LogRank.ShortMoves
