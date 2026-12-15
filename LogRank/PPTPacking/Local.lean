module
public import LogRank.PPTPacking.Lift
public import LogRank.PPTEquality.Gap

/-!
# A dimension-dependent bound for one separated ball
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Packing
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X I : Type} [Fintype X] [Fintype I]
  {u : X → I → ℝ} {c : I → ℝ} {γ R : ℝ}

open Sim (mismatch)

/-- Applying a test to a difference on both registers counts twice the loss. -/
lemma secant_loss {μ : Law X} {p : Law (X × X)} (hc : Coupling μ p)
    (ρ : X → State I) (T : Mat (I × I)) :
    p.E (fun z => form T ((ρ z.1).A - (ρ z.2).A) ((ρ z.1).A - (ρ z.2).A)) =
    2 * (μ.E (fun x => score T (ρ x) (ρ x)) -
      p.E (fun z => score T (ρ z.1) (ρ z.2))) := by
  have h₁ : p.E (fun z => score T (ρ z.1) (ρ z.1)) = μ.E (fun x => score T (ρ x) (ρ x)) := by
    simp only [Law.E,Fintype.sum_prod_type,← Finset.sum_mul,hc.1]
  have h₂ := EqComm.marginal hc (fun x => score T (ρ x) (ρ x))
  have h₃ := Sim.symmetric_E hc (fun z => score T (ρ z.1) (ρ z.2))
  simp only [Prod.fst_swap,Prod.snd_swap] at h₃
  simp only [form_sub,Law.E_sub,Law.E_add]
  unfold form
  unfold score at *
  rw [h₁,h₂,h₃]
  ring

def localCost (I : Type) [Fintype I] (γ : ℝ) :=
  4 * (log (2 * (Fintype.card I : ℝ)))^2 / (γ / 4096)^2

lemma localCost_nn (I : Type) [Fintype I] (γ : ℝ) : 0 ≤ localCost I γ := by
  unfold localCost
  positivity

/-- A ball of radius R uses the same accuracy parameter at every positive scale. -/
theorem local_bound (hp : ProductBound) (hγ : 0 < γ)
    (hu : ∀ x, UnitVec (u x)) (hc : UnitVec c) (hs : Secants u γ)
    (hR : 0 < R) (hb : ∀ x, gap (u x) c ≤ R^2)
    (hd : ∀ x y, x ≠ y → R^2/16 ≤ gap (u x) (u y)) :
    log (Fintype.card X) ≤ localCost I γ := by
  rcases le_or_gt 2 (Fintype.card X) with hn|hn
  swap
  · have he : Fintype.card X = 0 ∨ Fintype.card X = 1 := by omega
    rcases he with e|e <;> simp only [e,Nat.cast_zero,Nat.cast_one,log_zero,log_one] <;>
      exact localCost_nn _ _
  choose ρ hρ using fun x => polarize (hu x) hc hR (hb x)
  obtain ⟨T,ht,hg⟩ := hs
  have hh (x y : X) : (γ/128)*mismatch (x,y) ≤
      form (lift T) ((ρ x).A - (ρ y).A) ((ρ x).A - (ρ y).A) := by
    by_cases he : x = y
    · simp [he,mismatch,form]
    rw [mismatch,ite_eq_right he,mul_one,lift_form]
    let A := signed ((ρ x).A - (ρ y).A)
    have hA : (4*R) • A = ray (u x) - ray (u y) := by
      dsimp only [A]
      rw [signed_sub,smul_sub,hρ,hρ]
      abel
    have h := (mul_le_mul_of_nonneg_left (hd x y he)
      (by positivity : 0 ≤ 2*γ)).trans (hg x y)
    rw [← hA,form_smul] at h
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (4*R)^2)
    exact (le_of_eq (by ring : (4*R)^2 * (γ/128) = 2*γ*(R^2/16))).trans h
  have hX : (univ : Finset X).Nonempty := card_pos.mp (by rw [card_univ]; omega)
  let μ := Sim.flat univ hX
  obtain ⟨p,hc,hi,he⟩ := hp μ ρ ρ (γ/4096) (by positivity)
  have hm : p.E mismatch ≤ 1/16 := by
    have h : (γ/128) * p.E mismatch ≤ p.E (fun z =>
        form (lift T) ((ρ z.1).A - (ρ z.2).A) ((ρ z.1).A - (ρ z.2).A)) := by
      rw [← Law.E_mul_left]
      exact p.E_mono fun z _ => hh z.1 z.2
    rw [secant_loss hc] at h
    apply le_of_mul_le_mul_left _ (by positivity : 0 < γ/128)
    linarith only [h,(le_abs_self _).trans (he _ (lift_test ht))]
  have hl := Sim.info_lower hn (μ:=μ)
    (fun x => by simpa only [card_univ] using Sim.flat_le hX x) hc hm
  have hh := mul_le_mul (PPT.holevo_le μ ρ) (PPT.holevo_le μ ρ)
    (holevo_nn _ _) ((holevo_nn _ _).trans (PPT.holevo_le μ ρ))
  rw [Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat] at hh
  exact hl.trans ((mul_le_mul_of_nonneg_left (hi.trans
    (div_le_div_of_nonneg_right hh (sq_nonneg _))) (by norm_num : (0:ℝ) ≤ 4)).trans_eq
      (by unfold localCost; ring))

end LogRank.PPT.Packing
