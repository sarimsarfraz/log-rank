module
public import LogRank.TwoThirds.Descent
public import LogRank.TwoThirds.Interpolation
public import LogRank.Stretched.Range

/-! # Finite-output protocols on solvable groups -/
@[expose] public section
noncomputable section
namespace LogRank
open Finset Real
open scoped Classical

section
variable {X Y Z W : Type} {m n : ℕ}

lemma ValueProtocol.pad {f : X → Y → Z} (h : ValueProtocol f n) (m : ℕ) :
    ValueProtocol f (m+n) := by
  induction h with
  | leaf c _ => exact .leaf c _
  | alice q F n _ ih => rw [← Nat.add_assoc]; exact .alice q F (m+n) ih
  | bob q F n _ ih => rw [← Nat.add_assoc]; exact .bob q F (m+n) ih

lemma ValueProtocol.map {f : X → Y → Z} (h : ValueProtocol f n) (g : Z → W) :
    ValueProtocol (fun x y => g (f x y)) n := by
  induction h with
  | leaf c _ => exact .leaf _ _
  | alice q F n _ ih => exact .alice q (fun b x y => g (F b x y)) n ih
  | bob q F n _ ih => exact .bob q (fun b x y => g (F b x y)) n ih

lemma Protocol.followValue {f : X → Y → Bool} (h : Protocol f n)
    (F : Bool → X → Y → Z) (hf : ∀ b, ValueProtocol (F b) m) :
    ValueProtocol (fun x y => F (f x y) x y) (m+n) := by
  induction h with
  | leaf c n => simpa only [Nat.add_comm n m] using (hf c).pad n
  | alice q G n _ ih =>
    rw [← Nat.add_assoc]
    exact .alice q (fun b x y => F (G b x y) x y) (m+n) ih
  | bob q G n _ ih =>
    rw [← Nat.add_assoc]
    exact .bob q (fun b x y => F (G b x y) x y) (m+n) ih

theorem value_protocol_of_levels [Zero Z] (f : X → Y → Z) (S : Finset Z)
    (hf : ∀ x y, f x y ∈ S) (h : ∀ z, Protocol (fun x y => decide (f x y = z)) n) :
    ValueProtocol f (S.card * n) := by
  have test (T : Finset Z) :
      ValueProtocol (fun x y => if f x y ∈ T then f x y else 0) (T.card * n) := by
    induction T using Finset.induction_on with
    | empty => simpa using (ValueProtocol.leaf (X := X) (Y := Y) (0:Z) 0)
    | @insert v T hv ih =>
      let F (b : Bool) (x : X) (y : Y) := if b then v else if f x y ∈ T then f x y else 0
      have hF (b : Bool) : ValueProtocol (F b) (T.card * n) := by
        cases b
        · exact ih
        · exact .leaf v _
      rw [card_insert_of_notMem hv,Nat.succ_mul]
      convert (h v).followValue F hF using 1
      funext x y
      by_cases he : f x y = v <;> simp [F,he]
  simpa [hf] using test S

end

namespace TwoThirds

lemma recode {b r s : ℕ} (hs : s ≤ (r+1)^b + 1) (hp : 0 < s) :
    twoThirdsCost s ≤ exp (10^17 * (((b:ℝ)+2) * log (2 * ((r:ℝ)+1))) ^ (2/3:ℝ)) := by
  have hp' : (1:ℝ) ≤ s := Nat.one_le_cast.mpr hp
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (rpow_le_rpow
    (log_nonneg (by linarith : (1:ℝ) ≤ 2 * s)) (Stretched.recode_log hs hp) (by norm_num))
    (by positivity))

theorem complex_of_sign (h : SolvableTwoThirds) : SolvableComplexTwoThirds := by
  intro b G _ _ _ f hb
  let F := fun x y => f (x*y)
  let S := univ.image f
  let r := (Matrix.of F).rank
  let B := exp (10^17 * (((b:ℝ)+2) * log (2 * ((r:ℝ)+1))) ^ (2/3:ℝ))
  have hm (x y : G) : F x y ∈ S := mem_image_of_mem _ (mem_univ _)
  have ht (v : ℂ) : Protocol (fun x y => decide (F x y = v)) ⌊B⌋₊ := by
    let g (x : G) := decide (f x = v)
    obtain ⟨k,hk,hc⟩ := h G g
    have hr : (productMatrix g).rank ≤ (r+1)^b + 1 :=
      (level_rank F S hm v).trans
        (Nat.add_le_add_right (Nat.pow_le_pow_right (Nat.succ_pos _) hb) _)
    exact hk.mono (Nat.le_floor (hc.trans (recode hr (Products.rank_pos g))))
  refine ⟨_,value_protocol_of_levels F S hm ht,?_⟩
  rw [Nat.cast_mul]
  exact mul_le_mul (Nat.cast_le.mpr hb) (Nat.floor_le (exp_pos _).le) (by positivity)
    (Nat.cast_nonneg _)

theorem real_of_complex (h : SolvableComplexTwoThirds) : SolvableRealTwoThirds := by
  intro b G _ _ _ f hb
  have hc : (univ.image (fun x => (f x:ℂ))).card ≤ b := by
    rw [show (fun x => (f x:ℂ)) = Complex.ofReal ∘ f from rfl,← image_image]
    exact card_image_le.trans hb
  obtain ⟨k,hk,hcost⟩ := h b G _ hc
  let M := Matrix.of fun x y => f (x*y)
  change (k:ℝ) ≤ twoThirdsValueCost b (Complex.ofRealHom.mapMatrix M).rank at hcost
  rw [rank_complexify] at hcost
  exact ⟨k,hk.map Complex.re,hcost⟩

theorem complex_range (hi : Inverse) : SolvableComplexTwoThirds :=
  complex_of_sign (solvable hi)

theorem real_range (hi : Inverse) : SolvableRealTwoThirds :=
  real_of_complex (complex_range hi)

end TwoThirds
end LogRank
